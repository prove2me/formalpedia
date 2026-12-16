-- Prove2me | solution 1 for P03ATheorem
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-15T23:58:41.179101+00:00
-- url     : https://prove2.me/submissions/58cb59c2-fdc9-483f-be20-655a0a8a9902

module
public import Definitions.hex_f0.hex_35.Def_P03AResult
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Tactic.Ring
@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 750000
noncomputable section
namespace KernelCensus
open Finset Module Matrix
variable {K E : Type} [Field K] [Field E] [Algebra K E] [Fintype K] [Fintype E]
variable {σ : E ≃ₐ[K] E} {a : E} {t r : ℕ}

/-- Eliminate a pivot after normalization. Subtracting the transformed
relation shortens its support without losing a conjugate needed for induction. -/
private theorem relation {I : Type} [DecidableEq I] (h : Fixed σ) (v : I → E)
    (li : LinearIndependent K v) (S : Finset I) (c : I → E)
    (H : ∀ j : ℕ, j<S.card → ∑ i ∈ S, c i * (σ^j) (v i) = 0) : ∀ i ∈ S, c i=0 := by
  induction S using Finset.strongInductionOn generalizing c with
  | _ S ih =>
    intro p hp
    by_contra np
    let u := fun i => (c p)⁻¹ * c i
    have up : u p=1 := inv_mul_cancel₀ np
    have eu (j) (hj : j<S.card) : (∑ i ∈ S, u i * (σ^j) (v i)) = 0 := by
      unfold u;simp_rw [mul_assoc,← Finset.mul_sum,H j hj,mul_zero]
    let d := fun i => u i - σ.symm (u i)
    have dp : d p = 0 := by simp [d,up]
    have small (j) (hj : j < (S.erase p).card) :
        ∑ i ∈ S.erase p, d i * (σ^j) (v i) = 0 := by
      have lt := card_erase_lt_of_mem hp
      have b := congrArg σ.symm (eu (j+1) (by omega))
      simp only [map_sum,map_mul,map_zero,pow_succ',AlgEquiv.mul_apply,AlgEquiv.symm_apply_apply] at b
      rw [sum_erase_eq_sub hp,dp,zero_mul,sub_zero]
      unfold d;simp_rw [sub_mul,sum_sub_distrib,eu j (by omega),b,sub_self]
    have zero := ih (S.erase p) (erase_ssubset hp) d small
    have base (i : I) : ∃ b : K, i∈S → algebraMap K E b = u i := by
      by_cases w : i ∈ S
      · have z : d i=0 := if hi : i=p then hi.symm ▸ dp else zero _ (mem_erase.mpr ⟨hi,w⟩)
        have eq : σ (u i)=u i := by
          have b := congrArg σ (sub_eq_zero.mp (show u i - σ.symm (u i)=0 from z))
          simpa using b
        obtain ⟨b,hb⟩ := h _ eq;exact ⟨b,fun _ => hb⟩
      · exact ⟨0,fun hi => (w hi).elim⟩
    choose f hf using base
    have e : (∑ i ∈ S, f i • v i) = 0 := by
      apply Eq.trans _ (eu 0 (card_pos.mpr ⟨p,hp⟩))
      exact sum_congr rfl (fun i hi => by rw [Algebra.smul_def,hf i hi,pow_zero,AlgEquiv.one_apply])
    have eq := hf p hp
    rw [linearIndependent_iff'.mp li S f e p hp,map_zero,up] at eq;exact zero_ne_one eq

private def moore (σ : E ≃ₐ[K] E) (x : Fin r → E) : Matrix (Fin r) (Fin r) E :=
  Matrix.of fun i j => (σ^j.val) (x i)
private theorem invertible (h : Fixed σ) (x : Fin r → E) (li : LinearIndependent K x) :
    Function.Bijective (moore σ x).mulVec := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,rfl⟩
  apply Matrix.mulVec_injective_iff_isUnit.mpr
  apply Matrix.vecMul_injective_iff_isUnit.mp
  intro v w eq
  change v ᵥ* moore σ x = w ᵥ* moore σ x at eq
  have null : (v-w) ᵥ* moore σ x = 0 := by rw [sub_vecMul,eq,sub_self]
  apply sub_eq_zero.mp;funext i
  apply relation h x li univ (v-w) _ i (mem_univ _)
  intro j hj
  have jr : j < r := by simpa using hj
  exact congrFun null (⟨j,jr⟩ : Fin r)
private theorem evaluate (x : E) (c : Fin t → E) :
    op σ a c x = (∑ i : Fin t, c i * (σ^i.val) x) + a * (σ^t) x := by
  simp [op,LinearMap.sum_apply]

private theorem kernelBound (h : Fixed σ) (nz : a ≠ 0) (c : Fin t → E) :
    finrank K (LinearMap.ker (op σ a c)) ≤ t := by
  by_contra! lt
  let U := LinearMap.ker (op σ a c)
  let B := finBasis K U
  let j := Fin.castLEEmb (show t+1 ≤ finrank K U from lt)
  let x := fun i : Fin (t+1) => (B (j i) : E)
  have li : LinearIndependent K x := (B.linearIndependent.comp j j.injective).map' U.subtype
    (LinearMap.ker_eq_bot.mpr U.subtype_injective)
  let v : Fin (t+1) → E := Fin.snoc c a
  have e : moore σ x *ᵥ v = 0 := by
    funext i;change (∑ k, (σ^k.val) (x i) * v k) = 0
    rw [Fin.sum_univ_castSucc]
    have hz : op σ a c (x i) = 0 := (B (j i)).property
    rw [evaluate] at hz
    simpa [v,mul_comm] using hz
  have z := (invertible h x li).1 (show moore σ x *ᵥ v = moore σ x *ᵥ 0 by simpa using e)
  exact nz (by simpa [v] using congrFun z (Fin.last t))

private theorem countOn (h : Fixed σ) (a : E) (U : Submodule K E) (dim : finrank K U=r)
    (hr : r≤t) : Nat.card {c : Fin t → E // U ≤ LinearMap.ker (op σ a c)} = Fintype.card E ^ (t-r) := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hr
  let B := finBasisOfFinrankEq K U dim
  let x : Fin r → E := fun i => (B i : E)
  have li : LinearIndependent K x := B.linearIndependent.map' U.subtype
    (LinearMap.ker_eq_bot.mpr U.subtype_injective)
  let M := moore σ x
  have inv := invertible h x li
  let rhs (z : Fin l → E) := fun i : Fin r =>
    -((∑ j : Fin l, z j * (σ^(r+j.val)) (x i)) + a * (σ^(r+l)) (x i))
  let hd := fun c : Fin (r+l) → E => fun i : Fin r => c (Fin.castAdd l i)
  let tl := fun c : Fin (r+l) → E => fun j : Fin l => c (Fin.natAdd r j)
  have character (c : Fin (r+l) → E) : U ≤ LinearMap.ker (op σ a c) ↔ M *ᵥ hd c = rhs (tl c) := by
    have aux (i : Fin r) : op σ a c (x i) = (M *ᵥ hd c) i - rhs (tl c) i := by
      rw [evaluate,Fin.sum_univ_add];unfold rhs hd tl
      simp only [sub_neg_eq_add,Matrix.mulVec,dotProduct,M,moore,Matrix.of_apply,Fin.val_castAdd,Fin.val_natAdd]
      simp_rw [add_assoc,mul_comm]
    constructor
    · intro s;funext i;apply sub_eq_zero.mp;rw [←aux];exact s (B i).property
    · intro eq
      have vanish : (op σ a c).comp U.subtype = 0 := by
        apply B.ext;intro i;change op σ a c (x i) = 0;rw [aux,eq,sub_self]
      intro y hy;exact DFunLike.congr_fun vanish (⟨y,hy⟩ : U)
  let proj : {c : Fin (r+l) → E // U ≤ LinearMap.ker (op σ a c)} → (Fin l → E) := fun c => tl c.val
  have bij : Function.Bijective proj := by
    constructor
    · intro c d e
      have ee : tl c.val = tl d.val := e
      have m : hd c.val = hd d.val := inv.1 (by rw [(character _).mp c.property,(character _).mp d.property,ee])
      apply Subtype.ext;funext i
      exact Fin.addCases (fun j => congrFun m j) (fun j => congrFun ee j) i
    · intro z
      obtain ⟨v,hv⟩ := inv.2 (rhs z)
      have el : hd (Fin.append v z)=v := funext (Fin.append_left v z)
      have er : tl (Fin.append v z)=z := funext (Fin.append_right v z)
      exact ⟨⟨Fin.append v z,(character _).mpr (by rw [el,er];exact hv)⟩,er⟩
  rw [Nat.card_congr (Equiv.ofBijective proj bij),Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_fin]
  simp

private theorem planes (U : Submodule K E) (r : ℕ) :
    Nat.card {W : Submodule K E // finrank K W=r ∧ W≤U} = gaussian K (finrank K U) r := by
  let e : (Fin (finrank K U) → K) ≃ₗ[K] U := LinearEquiv.ofFinrankEq _ _ (by simp)
  let L := U.subtype.comp e.toLinearMap
  have inj : Function.Injective L := U.subtype_injective.comp e.injective
  have rank (T : Submodule K (Fin (finrank K U) → K)) : finrank K (T.map L) = finrank K T :=
    (T.equivMapOfInjective L inj).finrank_eq.symm
  let embed : {T : Submodule K (Fin (finrank K U) → K) // finrank K T = r} →
      {W : Submodule K E // finrank K W = r ∧ W≤U} := fun T => ⟨T.val.map L, (rank _).trans T.property,
        by rintro _ ⟨x,_,rfl⟩;exact (e x).property⟩
  have bij : Function.Bijective embed := by
    constructor
    · exact fun _ _ h => Subtype.ext (Submodule.map_injective_of_injective inj (congrArg Subtype.val h))
    · rintro ⟨W,hw,u⟩
      have eq : (W.comap L).map L=W := by
        ext y;constructor
        · rintro ⟨x,hx,rfl⟩;exact hx
        · intro hy
          obtain ⟨z,hz⟩ := e.surjective ⟨y,u hy⟩
          have z' : L z = y := congrArg Subtype.val hz
          exact ⟨z,show L z ∈ W from z'.symm ▸ hy,z'⟩
      exact ⟨⟨W.comap L, (rank _).symm.trans (by rw [eq,hw])⟩,Subtype.ext eq⟩
  exact (Nat.card_congr (Equiv.ofBijective embed bij)).symm

private theorem double (h : Fixed σ) (nz : a ≠ 0) (hr : r≤t) :
    (∑ j ∈ range (t+1), gaussian K j r * histogram σ a t j) =
    gaussian K (finrank K E) r * Fintype.card E ^ (t-r) := by
  classical
  have : Finite (Submodule K E) := Finite.of_injective (fun U : Submodule K E => (U : Set E)) SetLike.coe_injective
  letI : Fintype (Submodule K E) := Fintype.ofFinite _
  let R := (univ : Finset (Submodule K E)).filter fun U : Submodule K E => finrank K U=r
  let ker := fun c : Fin t → E => LinearMap.ker (op σ a c)
  let dim := fun c => finrank K (ker c)
  have rc : R.card = gaussian K (finrank K E) r := by
    have u := planes (⊤ : Submodule K E) r
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype] at u
    simpa [R] using u
  have count (c : Fin t → E) : (∑ U ∈ R, if U ≤ ker c then (1:ℕ) else 0) = gaussian K (dim c) r := by
    have u := planes (ker c) r
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype] at u
    rw [←sum_filter,←card_eq_sum_ones]
    simpa [R,filter_filter,dim] using u
  have many (U : Submodule K E) (hU : U∈R) : (∑ c : Fin t → E, if U≤ker c then (1:ℕ) else 0) = Fintype.card E^(t-r) := by
    have u := countOn h a U (mem_filter.mp hU).2 hr
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype] at u
    rw [←sum_filter,←card_eq_sum_ones];exact u
  have all : (∑ c : Fin t → E, gaussian K (dim c) r) = gaussian K (finrank K E) r * Fintype.card E^(t-r) := by
    simp_rw [←count];rw [sum_comm,sum_const_nat many,rc]
  have g := sum_fiberwise_of_maps_to (s:=univ) (t:=range (t+1)) (g:=dim)
    (fun c _ => mem_range.mpr (Nat.lt_succ_of_le (kernelBound h nz c))) (fun c => gaussian K (dim c) r)
  rw [←all,←g]
  apply sum_congr rfl;intro j _
  unfold histogram
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype,sum_const_nat (m:=gaussian K j r)
    (by intro c hc;rw [(mem_filter.mp hc).2]),mul_comm]

private theorem census (h : Fixed σ) (nz : a ≠ 0) (t : ℕ) : Census σ a t := by
  refine ⟨kernelBound h nz,?_,fun _ => double h nz⟩
  intro U d
  have single := countOn h a U d le_rfl
  rw [Nat.sub_self,pow_zero,Nat.card_eq_one_iff_unique] at single
  obtain ⟨c⟩ := single.2
  have upper := kernelBound h nz c.val
  have low := Submodule.finrank_mono c.property
  have eq := Submodule.eq_of_le_of_finrank_eq c.property (by omega)
  refine ⟨c.val,eq.symm,?_⟩
  intro z hz
  exact congrArg Subtype.val (single.1.allEq ⟨z,le_of_eq hz.symm⟩ c)
end KernelCensus
end

theorem solution : ∀ (K E : Type) [Field K] [Field E] [Algebra K E] [Fintype K] [Fintype E]
    (σ : E ≃ₐ[K] E) (a : E) (t : ℕ), KernelCensus.Fixed σ → a ≠ 0 →
    t ≤ Module.finrank K E → KernelCensus.Census σ a t := by
  exact fun _ _ _ _ _ _ _ _ _ _ h nz _ => KernelCensus.census h nz _
