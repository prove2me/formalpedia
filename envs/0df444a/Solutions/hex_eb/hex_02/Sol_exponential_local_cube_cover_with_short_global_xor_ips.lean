-- Prove2me | solution 1 for exponential_local_cube_cover_with_short_global_xor_ips
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-11-30T05:23:47.345974+00:00
-- url     : https://prove2.me/submissions/522254bc-ea46-42d3-b0f9-ad163adb14cf

import Definitions.hex_73.hex_7c.Def_B66P0613
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace SimplexModules

private noncomputable def fibProd {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module K X] [Module K Y]
    (A : X →ₗ[K] Y) (sur : Function.Surjective A) (b : Y) : X ≃ Y × {x : X // A x=b} := by
  classical
  let s := Function.surjInv sur
  have sec (z : Y) : A (s z)=z := Function.rightInverse_surjInv sur z
  exact { toFun := fun x => (A x,⟨x-s (A x)+s b,by simp [map_sub,sec]⟩), invFun := fun z => z.2.1-s b+s z.1,
          left_inv := by intro; simp, right_inv := by rintro ⟨z,⟨x,hx⟩⟩; ext <;> simp [map_sub,sec,hx] <;> abel }

private theorem col {r : ℕ} (v : NZ r) : simplex r (unit v)=v.1 := by
  classical
  simp [simplex,unit,Pi.single_apply,ite_smul]

private theorem dim {r : ℕ} : Fintype.card (NZ r)=2^r-1 := by
  classical
  rw [Fintype.card_subtype_compl]
  simp [V,K,Fintype.card_fun,ZMod.card]

private theorem weight {r : ℕ} (hr : 0<r) (L : V r →ₗ[K] K) (ne : L≠0) :
    (Finset.univ.filter fun v : NZ r => L v.1≠0).card=2^(r-1) := by
  classical
  have bin : ∀ z : K, z=0 ∨ z=1 := by decide
  have sz : Fintype.card (V r)=2^r := by simp [V,K,Fintype.card_fun,ZMod.card]
  obtain ⟨z,hz⟩ : ∃ z,L z≠0 := by by_contra! h; exact ne (LinearMap.ext fun x => h x)
  have sur : Function.Surjective L := by
    intro k; rcases bin k with e|e
    · exact ⟨0,by simp [e]⟩
    · exact ⟨z,((bin (L z)).resolve_left hz).trans e.symm⟩
  let S := {v : NZ r // L v.1≠0}
  have eq : S ≃ {v : V r // L v=1} := {
    toFun := fun v => ⟨v.1.1,(bin _).resolve_left v.2⟩,
    invFun := fun v => ⟨⟨v.1,fun hz => by have h := v.2; simp [hz] at h⟩,by rw [v.2]; decide⟩,
    left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  have c : (Finset.univ.filter fun v : NZ r => L v.1≠0).card=Fintype.card {v : V r // L v=1} := by
    rw [←Fintype.card_congr eq]; simp [S,Fintype.card_subtype]
  have p : 2^r=2*Fintype.card {v : V r // L v=1} := by
    rw [←sz,Fintype.card_congr (fibProd L sur 1),Fintype.card_prod,ZMod.card]
  have e : 2^r=2^(r-1)*2 := by conv_lhs => rw [show r=(r-1)+1 by omega,Nat.pow_succ]
  rw [c]; omega

private theorem extend {r : ℕ} (hr : 0<r) (c : Cube r) (sm : c.fixed.card<2^(r-1)) (b : V r) :
    ∃ x, agrees c x ∧ simplex r x=b := by
  classical
  let free : Submodule K (NZ r → K) :=
    { carrier := {x | ∀ i∈c.fixed,x i=0}
      zero_mem' := by simp
      add_mem' := by intro x y hx hy i hi; simp [hx i hi,hy i hi]
      smul_mem' := by intro t x hx i hi; simp [hx i hi] }
  by_contra no
  have bad : b-simplex r c.value ∉ free.map (simplex r) := by
    rintro ⟨x,hx,eq⟩
    apply no
    exact ⟨x+c.value,fun i hi => by simp [show x i=0 from hx i hi],by rw [map_add,eq]; simp⟩
  obtain ⟨L,hne,zero⟩ := Submodule.exists_dual_map_eq_bot_of_notMem bad inferInstance
  have ne : L≠0 := fun e => hne (by simp [e])
  have inc : (Finset.univ.filter fun v : NZ r => L v.1≠0)⊆c.fixed := by
    intro i hi
    by_contra off
    have f : unit i∈free := by
      intro j hj; have ji : j≠i := fun e => off (e ▸ hj)
      simp [unit,Pi.single_eq_of_ne ji]
    have mem : L (simplex r (unit i))∈(⊥ : Submodule K K) := by
      rw [←zero]; exact ⟨_,⟨_,f,rfl⟩,rfl⟩
    apply (Finset.mem_filter.mp hi).2
    simpa [col] using (Submodule.mem_bot K).mp mem
  have ge := Finset.card_le_card inc
  rw [weight hr L ne] at ge
  exact sm.not_ge ge

private theorem properTarget {r : ℕ} (M : Finset (Option (Fin r))) (hm : M≠Finset.univ) :
    ∃ b : V r, ∀ i∈M,Satisfied b i := by
  classical
  obtain ⟨missing,no⟩ : ∃ x : Option (Fin r), x∉M := by
    by_contra! nn
    exact hm (Finset.eq_univ_of_forall nn)
  cases missing with
  | none =>
    refine ⟨0,?_⟩
    intro i hi; cases i with
    | none => exact (no hi).elim
    | some j => rfl
  | some j =>
    refine ⟨unit j,?_⟩
    intro i hi; cases i with
    | none => simp [Satisfied,unit,Pi.single_apply]
    | some i =>
      have h : i≠j := fun eq => no (eq ▸ hi)
      simp [Satisfied,unit,Pi.single_eq_of_ne h]

private noncomputable def cubeEq {r : ℕ} (c : Cube r) :
    {x : NZ r → K // agrees c x} ≃ ({i : NZ r // i∉c.fixed} → K) := by
  classical
  exact {
    toFun := fun x i => x.1 i.1
    invFun := fun f => ⟨fun i => if h : i∈c.fixed then c.value i else f ⟨i,h⟩,fun i hi => dif_pos hi⟩
    left_inv := by intro x; ext i; by_cases hi : i∈c.fixed <;> simp [hi,x.2 i]
    right_inv := by intro f; ext i; simp [i.2] }

private theorem lower {r : ℕ} (hr : 0<r) {J : Type} [Fintype J] (C : J → Cube r)
    (ref : ∀ j,locallyRefutes (C j)) (covers : ∀ x,∃ j,agrees (C j) x) : 2^(2^(r-1))≤Fintype.card J := by
  classical
  let b := 2^r-1
  let d := 2^(r-1)
  let cubes := fun j => Finset.univ.filter (agrees (C j))
  have u (j : J) : d≤(C j).fixed.card := by
    by_contra! sm
    obtain ⟨M,hm,no⟩ := ref j
    obtain ⟨v,hv⟩ := properTarget M hm
    obtain ⟨x,hx,eq⟩ := extend hr (C j) sm v
    exact no x hx (eq ▸ hv)
  have bound (j : J) : (cubes j).card*2^d≤2^b := by
    have n : (cubes j).card=2^(b-(C j).fixed.card) := by
      rw [show (cubes j).card=Fintype.card {x // agrees (C j) x} by simp [cubes,Fintype.card_subtype],
        Fintype.card_congr (cubeEq (C j)),Fintype.card_fun,ZMod.card,Fintype.card_subtype_compl]
      simp [dim,b]
    rw [n,←pow_add]
    apply Nat.pow_le_pow_right (by decide)
    have ll := u j
    have upper := (C j).fixed.card_le_univ
    simp only [Fintype.card_finset,Finset.card_univ,dim] at upper
    omega
  have all : (Finset.univ : Finset (NZ r → K))=Finset.univ.biUnion cubes := by
    ext x; simp only [Finset.mem_univ,true_iff,Finset.mem_biUnion]
    obtain ⟨j,hj⟩ := covers x
    exact ⟨j,trivial,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
  have kn : (Finset.univ : Finset (NZ r → K)).card=2^b := by simp [dim,b,K,Fintype.card_fun,ZMod.card]
  have res : 2^b * 2^d≤Fintype.card J*2^b := calc
    _ ≤ (∑ j,(cubes j).card)*2^d := Nat.mul_le_mul_right _ (by rw [←kn,all]; exact Finset.card_biUnion_le)
    _ = ∑ j,(cubes j).card*2^d := Finset.sum_mul ..
    _ ≤ ∑ _ : J, 2^b := Finset.sum_le_sum (fun j _ => bound j)
    _ = _ := by simp
  rw [mul_comm (2^b) (2^d)] at res
  exact Nat.le_of_mul_le_mul_right res (Nat.two_pow_pos _)

private theorem gatePolynomial {R : Type*} [CommRing R] (two : (2:R)=0) (a b c : R) :
    violation a b c=a+b+c := by
  simp [violation,indicator]
  linear_combination (2*a*b*c-a*b-a*c-b*c)*two

private theorem doubleZero {R : Type*} [CommRing R] (two : (2:R)=0) (a : R) : a+a=0 := by linear_combination a*two

private theorem chainSum {R : Type*} [CommRing R] (two : (2:R)=0) (x a b : ℕ → R) (m : ℕ) :
    chain x a b m = a 0+a m+∑ j∈Finset.range m,b j*x j := by
  induction m with
  | zero => simp [chain,doubleZero two]
  | succ m ih =>
    unfold chain at *
    rw [Finset.sum_range_succ,Finset.sum_range_succ,ih,gatePolynomial two]
    linear_combination (a m)*two

private theorem coeffCancels {R : Type*} [CommRing R] [Algebra K R] {r : ℕ} (v : NZ r) :
    (∑ i : Option (Fin r),rowCoeff v i)= (0:R) := by
  let f := algebraMap K R
  have isBit (a : K) : (if a=0 then 0 else 1 : R)=f a := by
    have bin : ∀ z : K,z=0 ∨ z=1 := by decide
    rcases bin a with ha|ha <;> simp [ha,f]
  classical
  rw [Fintype.sum_option]
  change (if (∑ i,v.1 i)=0 then 0 else 1)+∑ i,(if v.1 i=0 then 0 else 1)=(0:R)
  simp only [isBit,←map_sum,←map_add]
  have h : ∀ a : K, a+a=0 := by decide
  rw [h,map_zero]

private theorem shortIPS {R : Type*} [CommRing R] [Algebra K R] {r m : ℕ} (vs : Fin m → NZ r)
    (x : Fin m → R) (aux : Option (Fin r) → ℕ → R) :
    (∑ i : Option (Fin r), (∑ j : Fin m, violation (aux i j.val) (rowCoeff (vs j) i*x j) (aux i (j.val+1))) +
      ∑ i : Option (Fin r), (aux i 0+aux i m+if i=none then 1 else 0)) = 1 := by
  have two : (2:R)=0 := by
    have e : (2:K)=0 := by decide
    have z := congrArg (algebraMap K R) e
    rw [map_ofNat,map_zero] at z
    exact z
  have oneRow (i : Option (Fin r)) :
      (∑ j : Fin m, violation (aux i j.val) (rowCoeff (vs j) i*x j) (aux i (j.val+1))) =
        aux i 0+aux i m+∑ j : Fin m,rowCoeff (vs j) i*x j := by
    let xx := fun n => if h : n<m then x ⟨n,h⟩ else 0
    let ww : ℕ → R := fun n => if h : n<m then rowCoeff (vs ⟨n,h⟩) i else 0
    have T := chainSum two xx (aux i) ww m
    unfold chain at T
    rw [←Fin.sum_univ_eq_sum_range,←Fin.sum_univ_eq_sum_range] at T
    simpa [xx,ww] using T
  rw [←Finset.sum_add_distrib]
  have eq (i : Option (Fin r)) :
      (∑ j : Fin m, violation (aux i j.val) (rowCoeff (vs j) i*x j) (aux i (j.val+1))) +
        (aux i 0+aux i m+if i=none then 1 else 0) =
        (∑ j : Fin m,rowCoeff (vs j) i*x j)+(if i=none then 1 else 0) := by
    rw [oneRow]
    linear_combination (aux i 0+aux i m)*two
  simp only [eq,Finset.sum_add_distrib]
  rw [Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ)]
  simp only [←Finset.sum_mul,coeffCancels,zero_mul,Finset.sum_const_zero,zero_add]
  simp

end SimplexModules

open SimplexModules

theorem solution {J R : Type} [Fintype J] [CommRing R] [Algebra K R]
    (r : ℕ) (hr : 0<r) (C : J → Cube r) :
    (Fintype.card (NZ r)=2^r-1) ∧
    ((∀ j,locallyRefutes (C j)) → (∀ x,∃ j,agrees (C j) x) → 2^(2^(r-1))≤Fintype.card J) ∧
    (∀ (e : Fin (2^r-1) ≃ NZ r) (x : Fin (2^r-1) → R) (aux : Option (Fin r) → ℕ → R),
      (∑ i : Option (Fin r), (∑ j : Fin (2^r-1), violation (aux i j.val) (rowCoeff (e j) i*x j) (aux i (j.val+1))) +
        ∑ i : Option (Fin r), (aux i 0+aux i (2^r-1)+if i=none then 1 else 0)) = 1) := by
  exact ⟨dim,lower hr C,fun e x aux => shortIPS e x aux⟩
