-- Prove2me | solution 1 for compressed_subcube_parity_cover
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-11-30T05:22:03.451918+00:00
-- url     : https://prove2.me/submissions/f3fe4753-4af0-4c68-aa4f-275bed4224dc

import Definitions.hex_cc.hex_49.Def_B66P0611
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

open ExplicitSubcubeParity

private theorem bin : ∀ z : F2,z=0 ∨ z=1 := by decide
private noncomputable def mask {b K : ℕ} (C : Fin K → Cube b) (i : Fin b) (s : Bool) : Row K →ₗ[F2] Row K where
  toFun v := fun j => match j with
    | none => v none | some k => if C k i=none ∨ C k i=some s then v (some k) else 0
  map_add' v w := by ext j; cases j <;> simp; split <;> simp
  map_smul' a v := by ext j; cases j <;> simp
private theorem child {b K : ℕ} (C : Fin K → Cube b) (x : Assignment b) (i : Fin b) (s : Bool) :
    row C (i.val+1) (Function.update x i s)=mask C i s (row C i.val x) := by
  classical
  funext j; cases j with
  | none => rfl
  | some k =>
    have h : fits (C k) (Function.update x i s) (i.val+1) ↔ fits (C k) x i.val ∧ (C k i=none ∨ C k i=some s) := by
      constructor
      · intro H; refine ⟨fun j hj => ?_,by simpa using H i (Nat.lt_succ_self _)⟩
        have ne : j≠i := fun e => (Nat.lt_irrefl _ (e ▸ hj)); simpa [Function.update_of_ne ne] using H j (by omega)
      · rintro ⟨H,G⟩ j hj; by_cases ne : j=i
        · subst j; simpa using G
        · have neq : j.val≠i.val := fun e => ne (Fin.ext e)
          have hlt : j.val < i.val := by omega
          simpa [Function.update_of_ne ne] using H j hlt
    by_cases e : C k i=none ∨ C k i=some s <;> simp [row,mask,h,e]
private theorem compress {b K : ℕ} (C : Fin K → Cube b) (t : ℕ) (B : Finset (Assignment b)) :
    ∃ E⊆B, E.card≤K+1 ∧ rowSpan C t E=rowSpan C t B := by
  classical
  let U := row C t '' (B : Set (Assignment b))
  obtain ⟨F,sub,num,equal,_⟩ := Submodule.exists_finset_span_eq_linearIndepOn F2 U
  have pick (u : F) : ∃ p : Assignment b,p∈B ∧ row C t p=u.1 := sub u.2
  choose g hg eq using pick
  let E := Finset.univ.image g
  refine ⟨E,?_,?_,?_⟩
  · intro p hp; obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hp; exact hg u
  · have le : E.card≤F.card := (Finset.card_image_le.trans (by simp))
    rw [num] at le; apply le.trans; simpa [Row] using (Submodule.finrank_le (Submodule.span F2 U))
  · have image : row C t '' (E : Set (Assignment b))=(F : Set (Row K)) := by
      ext v; constructor
      · rintro ⟨p,hp,rfl⟩; obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hp; rw [eq]; exact u.2
      · intro hv; let u : F := ⟨v,hv⟩; exact ⟨g u,Finset.mem_image_of_mem _ (Finset.mem_univ u),eq u⟩
    simpa only [rowSpan,image] using (show Submodule.span F2 (row C t '' (E : Set _))=Submodule.span F2 U by rw [image]; exact equal)
private theorem traceStage {b K : ℕ} (C : Fin K → Cube b) (t : ℕ) (ht : t≤b) :
    ∃ B, Trace C t B ∧ B.card≤K+1 ∧ ∀ x,row C t x∈rowSpan C t B := by
  classical
  induction t with
  | zero =>
    refine ⟨_,Trace.root,by simp,fun x => ?_⟩
    apply Submodule.subset_span; refine ⟨fun _ => false,Finset.mem_singleton_self _,?_⟩
    funext j; cases j <;> simp [row,fits]
  | succ t ih =>
    obtain ⟨B,prev,_,basis⟩ := ih (by omega)
    let i : Fin b := ⟨t,by omega⟩
    obtain ⟨E,sub,cap,e⟩ := compress C (t+1) (kids B i)
    refine ⟨E,.step prev i.isLt sub cap e,cap,?_⟩; intro x; rw [e]
    let W := rowSpan C (t+1) (kids B i)
    have lift : rowSpan C t B≤W.comap (mask C i (x i)) := by
      apply Submodule.span_le.mpr; rintro _ ⟨p,hp,rfl⟩
      change mask C i (x i) (row C i.val p)∈W
      rw [←child]; apply Submodule.subset_span
      refine ⟨_,Finset.mem_biUnion.mpr ⟨p,hp,?_⟩,rfl⟩; cases x i <;> simp
    have H : mask C i (x i) (row C i.val x)∈W := lift (basis x)
    rw [←child,Function.update_eq_self] at H; exact H
private theorem forbid {b K : ℕ} (C : Fin K → Cube b) (W : Finset (Assignment b)) (hW : shortWitness C W)
    (a : Fin K → F2) (hc : parityCover C a) : False := by
  classical
  have z : (W.card : F2)=0 := calc
    _ = ∑ x∈W, ∑ j,a j*cubeIndicator (C j) x := by rw [Finset.sum_congr rfl (fun x _ => hc x)]; simp
    _ = ∑ j,a j*(∑ x∈W,cubeIndicator (C j) x) := by rw [Finset.sum_comm]; simp [Finset.mul_sum]
    _ = 0 := by simp [hW.2.2]
  have hz := congrArg ZMod.val z
  have odd := hW.2.1; simp [F2,ZMod.val_natCast] at hz; omega
private theorem iffWitness {b K : ℕ} (C : Fin K → Cube b) (B : Finset (Assignment b))
    (cap : B.card≤K+1) (full : ∀ x,row C b x∈rowSpan C b B) :
    (¬∃ a,parityCover C a) ↔ ∃ W⊆B,shortWitness C W := by
  classical
  constructor
  · intro no
    let U := rowSpan C b B
    let e : Row K := Pi.single none 1
    have mem : e∈U := by
      by_contra off; obtain ⟨L,ne,kill⟩ := Submodule.exists_dual_map_eq_bot_of_notMem off inferInstance
      let u := fun j : Option (Fin K) => L (Pi.single j 1)
      have one : u none=1 := (bin _).resolve_left ne
      have eval (v : Row K) : L v=∑ j,v j*u j := by
        conv_lhs => rw [pi_eq_sum_univ' v]
        simp [u,map_sum]
      apply no; refine ⟨fun j => u (some j),fun x => ?_⟩
      have z : L (row C b x)=0 := (Submodule.mem_bot F2).mp (by rw [←kill]; exact ⟨_,full x,rfl⟩)
      rw [eval,Fintype.sum_option] at z
      change (1:F2)*u none+(∑ j,cubeIndicator (C j) x*u (some j))=0 at z
      rw [one,one_mul] at z; simp_rw [mul_comm (u (some _))] ; exact (bin _).resolve_left (fun eq => by simp [eq] at z)
    obtain ⟨a,ha⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' F2 (s:=B) (v:=row C b)).mp mem
    let W := B.filter fun x => a x=1
    have h (j : Option (Fin K)) : ∑ x∈W,row C b x j=e j := by
      have val := congrFun ha j
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at val
      rw [←val]; rw [Finset.sum_filter]; apply Finset.sum_congr rfl; intro x _
      rcases bin (a x) with h|h <;> simp [h]
    have card : (W.card : F2)=1 := by simpa [row,e] using h none
    have odd := (congrArg ZMod.val card).trans (show ZMod.val (1 : F2)=1 by decide)
    refine ⟨W,Finset.filter_subset ..,(Finset.card_le_card (Finset.filter_subset ..)).trans cap,by simpa [F2,ZMod.val_natCast] using odd,fun j => ?_⟩
    simpa [row,cubeIndicator,e,Pi.single_eq_of_ne] using h (some j)
  · rintro ⟨W,_,cert⟩ ⟨a,h⟩; exact forbid C W cert a h
theorem solution {b K : ℕ} (C : Fin K → ExplicitSubcubeParity.Cube b) :
    (∀ (B : Finset (ExplicitSubcubeParity.Assignment b)) (i : Fin b), (ExplicitSubcubeParity.kids B i).card≤2*B.card) ∧
    ∃ B : Finset (ExplicitSubcubeParity.Assignment b), ExplicitSubcubeParity.Trace C b B ∧ B.card≤K+1 ∧
      (∀ x, ExplicitSubcubeParity.row C b x∈ExplicitSubcubeParity.rowSpan C b B) ∧
      ((¬∃ a,ExplicitSubcubeParity.parityCover C a) ↔ ∃ W⊆B, ExplicitSubcubeParity.shortWitness C W) := by
  classical
  refine ⟨fun B i => ?_,?_⟩
  · unfold kids; rw [Nat.mul_comm]; apply Finset.card_biUnion_le_card_mul; intro p _
    exact (Finset.card_insert_le ..).trans (by simp)
  · obtain ⟨B,trace,cap,rep⟩ := traceStage C b le_rfl
    exact ⟨B,trace,cap,rep,iffWitness C B cap rep⟩
