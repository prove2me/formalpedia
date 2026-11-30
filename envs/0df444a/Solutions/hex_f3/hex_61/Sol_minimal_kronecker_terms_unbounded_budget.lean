-- Prove2me | solution 1 for minimal_kronecker_terms_unbounded_budget
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-11-30T05:19:49.456636+00:00
-- url     : https://prove2.me/submissions/221e548b-d4e0-4561-83f2-605838f60cfd

import Definitions.hex_58.hex_d3.Def_B66P0606
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
open KroneckerBudget Matrix
private theorem bin : ∀ z : F,z=0 ∨ z=1 := by decide
private theorem nz {k : ℕ} {x : V k} (h : x≠0) : ∃ i,x i=1 := by
  by_contra! no; apply h; funext i; exact (bin _).resolve_right (no i)
private theorem dotUnit {k : ℕ} (u : V k) (i : Fin k) : dot u (e i)=u i := by simp [dot,e,Pi.single_apply,mul_ite]
private theorem unitDot {k : ℕ} (x : V k) (i : Fin k) : dot (e i) x=x i := by simp [dot,e,Pi.single_apply,ite_mul]
private theorem unitSplit {I : Type} {k : ℕ} (Q : V k →ₗ[F] Mat I) : assembles Q e (fun i => Q (e i)) := by
  intro x; simp_rw [unitDot]
  conv_lhs => rw [pi_eq_sum_univ' x,map_sum]
  simp only [map_smul]
  rfl
private theorem terms {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] {k : ℕ} (Q : V k →ₗ[F] Mat I)
    (inj : Function.Injective Q) (u : J → V k) (v : J → Mat I) (h : assembles Q u v) (R : ℕ)
    (fixed : ∀ x≠0,(Q x).rank=R) : k≤Fintype.card J ∧ (Fintype.card J=k → budget u v=k*R) := by
  classical
  let P : V k →ₗ[F] (J → F) := {
    toFun := fun x j => dot (u j) x
    map_add' := fun x y => by ext j; simp [dot,mul_add,Finset.sum_add_distrib]
    map_smul' := fun t x => by ext j; simp [dot,Finset.mul_sum,mul_left_comm] }
  let W := fun c : J → F => ∑ j,c j • v j
  have eq (x : V k) : Q x=W (P x) := h x
  have inject : Function.Injective P := fun x y e => inj (by rw [eq,eq,e])
  refine ⟨by simpa [V] using LinearMap.finrank_le_finrank_of_injective inject,?_⟩
  intro dim
  have psur : Function.Surjective P := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [V,dim])).mp inject
  have lift (j : J) : ∃ x : V k, Q x=v j ∧ x≠0 ∧ u j≠0 := by
    obtain ⟨x,hx⟩ := psur (Pi.single j 1)
    have H : dot (u j) x=1 := by simpa [P] using congrFun hx j
    refine ⟨x,?_,fun z => by simp [z,dot] at H,fun z => by simp [z,dot] at H⟩
    rw [eq,hx]; simp [W,Pi.single_apply,ite_smul]
  have rv (j : J) : (if u j=0 then 0 else (v j).rank)=R := by
    obtain ⟨x,e,p,q⟩ := lift j
    simp [q,←e,fixed x p]
  simp [budget,rv,dim]
private theorem diagInj (k : ℕ) : Function.Injective (diagMap k) := by
  classical
  intro x y h; funext i
  have ne : e i≠0 := by intro h; have E := congrFun h i; simp [e] at E
  let a : NZ k := ⟨e i,ne⟩
  have H := congrArg (fun W : Mat (NZ k) => W a a) h
  simpa [diagMap,a,unitDot] using H
private theorem cardNZ (k : ℕ) : Fintype.card (NZ k)=2^k-1 := by
  classical
  unfold NZ; rw [Fintype.card_subtype_compl]; simp [V,F,ZMod.card]
private theorem weight {k : ℕ} (hk : 0<k) (x : V k) (hx : x≠0) : (diagMap k x).rank=2^(k-1) := by
  classical
  let lab := fun a : V k => dot a x
  have add (a b : V k) : lab (a+b)=lab a+lab b := by simp [lab,dot,add_mul,Finset.sum_add_distrib]
  obtain ⟨i,hi⟩ := nz hx
  have one : lab (e i)=1 := by simp [lab,unitDot,hi]
  have z : e i+e i=0 := by ext j; exact ZModModule.add_self (e i j)
  let P := {a : V k // lab a=1}; let N := {a : V k // lab a=0}
  have equiv : P≃N := {
    toFun := fun a => ⟨a.1+e i,by rw [add,one,a.2]; decide⟩
    invFun := fun a => ⟨a.1+e i,by rw [add,one,a.2,zero_add]⟩
    left_inv := by intro a; apply Subtype.ext; change a.1+e i+e i=a.1; rw [add_assoc,z,add_zero]
    right_inv := by intro a; apply Subtype.ext; change a.1+e i+e i=a.1; rw [add_assoc,z,add_zero] }
  have eq : {a : NZ k // lab a.1≠0} ≃ P := {
    toFun := fun a => ⟨a.1.1,(bin _).resolve_left a.2⟩
    invFun := fun a => ⟨⟨a.1,fun z => by have h := a.2; simp [z,lab,dot] at h⟩,by rw [a.2]; decide⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  have eqN : {a : V k // ¬lab a=1} ≃ N := Equiv.subtypeEquivRight (fun a => ⟨fun n => (bin _).resolve_right n,fun z n => zero_ne_one (z.symm.trans n)⟩)
  have sz : Fintype.card (V k)=2^k := by simp [V,F,ZMod.card]
  have total : Fintype.card P+Fintype.card N=2^k := by
    change Fintype.card {a : V k // lab a=1}+Fintype.card N=2^k
    rw [←Fintype.card_congr eqN,Fintype.card_subtype_compl,←sz]
    have le := Fintype.card_subtype_le (fun a : V k => lab a=1); omega
  rw [show diagMap k x=diagonal (fun a : NZ k => lab a.1) by rfl,rank_diagonal,Fintype.card_congr eq]
  have pe := Fintype.card_congr equiv
  have p : 2^k=2^(k-1)*2 := by conv_lhs => rw [show k=(k-1)+1 by omega,pow_succ]
  omega
private theorem diagOld (k : ℕ) : assembles (diagMap k) (fun a : NZ k => a.1) (units k) ∧ budget (fun a : NZ k => a.1) (units k)=2^k-1 := by
  classical
  refine ⟨?_,?_⟩
  · intro x; ext i j; by_cases h : i=j
    · subst j; simp [diagMap,units,Matrix.sum_apply,Pi.single_apply,mul_ite]
    · simp [diagMap,units,Matrix.sum_apply,Matrix.diagonal_apply_ne _ h]
  · have r (a : NZ k) : (units k a).rank=1 := by
      rw [units,rank_diagonal]
      let e : {i : NZ k // Pi.single (M:=fun _ => F) a 1 i≠0} ≃ Unit := {
        toFun := fun _ => (), invFun := fun _ => ⟨a,by simp⟩
        left_inv := by intro i; apply Subtype.ext; by_contra n; exact i.2 (by simp [Pi.single_apply,n])
        right_inv := fun _ => rfl }
      simp [Fintype.card_congr e]
    have ne (a : NZ k) : a.1≠0 := a.2
    simp [budget,r,ne,cardNZ]
private theorem smallFacts : assembles small smallU smallW ∧ budget smallU smallW=3 ∧ Function.Injective small ∧ ∀ x≠0,(small x).rank=2 := by
  classical
  have asm : assembles small smallU smallW := by
    exact (show ∀ x : V 2, small x=∑ j,dot (smallU j) x • smallW j by decide)
  have inj : Function.Injective small := by
    intro x y h; ext i; fin_cases i
    · simpa [small,matPair] using congrArg (fun M : Mat (Fin 2) => M 0 0) h
    · simpa [small,matPair] using congrArg (fun M : Mat (Fin 2) => M 0 1) h
  have dets : ∀ x : V 2,x≠0 → (small x).det≠0 := by decide
  have ranks (i : Fin 3) : (smallW i).rank=1 := by
    fin_cases i
    · have e : smallW 0=diagonal (![1,0] : Fin 2 → F) := by decide
      change (smallW 0).rank=1
      rw [e,rank_diagonal]; decide
    · have e : smallW 1=diagonal (![0,1] : Fin 2 → F) := by decide
      change (smallW 1).rank=1
      rw [e,rank_diagonal]; decide
    · have l : (smallW 2).rank≤1 := by
        change (smallW 2).rank≤1
        let P := (!![1;1] : Matrix (Fin 2) (Fin 1) F)
        let Q := (!![1,1] : Matrix (Fin 1) (Fin 2) F)
        have e : smallW 2=P*Q := by decide
        rw [e]; exact (Matrix.rank_mul_le_left ..).trans (by simpa using Matrix.rank_le_card_width P)
      have p : 0<(smallW 2).rank := by
        by_contra! h
        have q : LinearMap.range (smallW 2).mulVecLin=⊥ := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero h)
        have w : (smallW 2).mulVecLin (e 0)∈LinearMap.range (smallW 2).mulVecLin := ⟨_,rfl⟩
        rw [q] at w; exact (by decide : (smallW 2).mulVecLin (e 0)≠0) ((Submodule.mem_bot F).mp w)
      change (smallW 2).rank=1; omega
  have u : ∀ i : Fin 3, smallU i≠0 := by decide
  exact ⟨asm,by simp [budget,u,ranks],inj,fun x ne => by simpa using Matrix.rank_of_det_ne_zero (dets x ne)⟩
theorem solution :
    KroneckerBudget.assembles KroneckerBudget.small KroneckerBudget.smallU KroneckerBudget.smallW ∧ KroneckerBudget.budget KroneckerBudget.smallU KroneckerBudget.smallW=3 ∧
    (∃ (u : Fin 2 → KroneckerBudget.V 2) (v : Fin 2 → KroneckerBudget.Mat (Fin 2)), KroneckerBudget.assembles KroneckerBudget.small u v) ∧
    (∀ (J : Type) [Fintype J] (u : J → KroneckerBudget.V 2) (v : J → KroneckerBudget.Mat (Fin 2)), KroneckerBudget.assembles KroneckerBudget.small u v →
      2≤Fintype.card J ∧ (Fintype.card J=2 → KroneckerBudget.budget u v=4)) ∧
    (∀ k, 0<k → Fintype.card (KroneckerBudget.NZ k)=2^k-1 ∧
      KroneckerBudget.assembles (KroneckerBudget.diagMap k) (fun a : KroneckerBudget.NZ k => a.1) (KroneckerBudget.units k) ∧
      KroneckerBudget.budget (fun a : KroneckerBudget.NZ k => a.1) (KroneckerBudget.units k)=2^k-1 ∧
      (∃ (u : Fin k → KroneckerBudget.V k) (v : Fin k → KroneckerBudget.Mat (KroneckerBudget.NZ k)), KroneckerBudget.assembles (KroneckerBudget.diagMap k) u v) ∧
      (∀ (J : Type) [Fintype J] (u : J → KroneckerBudget.V k) (v : J → KroneckerBudget.Mat (KroneckerBudget.NZ k)), KroneckerBudget.assembles (KroneckerBudget.diagMap k) u v →
        k≤Fintype.card J ∧ (Fintype.card J=k → KroneckerBudget.budget u v=k*2^(k-1)))) ∧
    (∀ M : ℕ, ∃ k>0, M*(2^k-1)<k*2^(k-1)) := by
  obtain ⟨asmb,cost,inj,rk⟩ := smallFacts
  refine ⟨asmb,cost,⟨e,_,unitSplit small⟩,?_,?_,?_⟩
  · intro J _ u v h; exact terms small inj u v h 2 rk
  · intro k hk; obtain ⟨asm,cst⟩ := diagOld k
    exact ⟨cardNZ k,asm,cst,⟨e,_,unitSplit (diagMap k)⟩,fun J _ u v h => terms _ (diagInj k) u v h _ (weight hk)⟩
  · intro M; refine ⟨2*M+1,by omega,?_⟩
    rw [show 2*M+1-1=2*M by omega,pow_succ]
    have p := Nat.two_pow_pos (2*M)
    calc
      _ ≤ M*(2^ (2*M)*2) := Nat.mul_le_mul_left _ (Nat.sub_le ..)
      _ = (2*M)*2^(2*M) := by ring
      _ < (2*M+1)*2^(2*M) := Nat.mul_lt_mul_of_pos_right (by omega) p
