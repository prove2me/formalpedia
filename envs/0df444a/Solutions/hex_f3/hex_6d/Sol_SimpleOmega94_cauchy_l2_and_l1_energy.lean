-- Prove2me | solution 1 for SimpleOmega94.cauchy_l2_and_l1_energy
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T12:52:48.367934+00:00
-- url     : https://prove2.me/submissions/ac60e598-df0d-4a94-bc39-a65bb81e5bf2

import Definitions.hex_68.hex_eb.Def_SimpleOmega94_SpectralSpace
import Definitions.hex_0c.hex_9c.Def_SimpleOmega94_CauchyPairing
import Theorems.hex_17.hex_b2.Thm_SimpleOmega94_lambda_dim_growth
import Theorems.hex_72.hex_84.Thm_SimpleOmega94_price_basics
import Theorems.hex_5b.hex_6a.Thm_SimpleOmega94_squared_midpoint_consequences
import Theorems.hex_e9.hex_c6.Thm_SimpleOmega94_cauchy_cluster_fusion
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Analysis.Complex.ExponentialBounds

set_option autoImplicit false

open BigOperators PiTensorProduct TensorProduct
open scoped Classical

namespace SimpleOmega94

section Helpers

/-! ### Module 1: Price basics wrappers and `piTensorObj` coordinate-tensor algebra -/

private lemma price_scale_nonneg {K : Type} [Field K] {d : ℕ} {hd : 1 < d} (P : Price K d hd) :
    0 ≤ P.scale :=
  (price_basics.1 K hd P).1

private lemma price_eval_nonneg {K : Type} [Field K] {d : ℕ} {hd : 1 < d} (P : Price K d hd)
    {X : MME.TensorObj K d} (hX : X.t ≠ 0) : 0 ≤ P.eval X :=
  (price_basics.1 K hd P).2.1 X hX

private lemma price_eval_mono {K : Type} [Field K] {d : ℕ} {hd : 1 < d} (P : Price K d hd)
    {X Y : MME.TensorObj K d} (h : MME.TensorObj.Restrict X Y) (hX : X.t ≠ 0) :
    P.eval X ≤ P.eval Y :=
  (price_basics.1 K hd P).2.2.1 X Y h hX

private lemma price_eval_kron {K : Type} [Field K] {d : ℕ} {hd : 1 < d} (P : Price K d hd)
    {X Y : MME.TensorObj K d} (hX : X.t ≠ 0) (hY : Y.t ≠ 0) :
    P.eval (MME.TensorObj.kron X Y) = P.eval X + P.eval Y :=
  (price_basics.1 K hd P).2.2.2.1 X Y hX hY

private lemma price_eval_diag {K : Type} [Field K] {d : ℕ} {hd : 1 < d} (P : Price K d hd)
    {q : ℕ} (hq : 0 < q) :
    P.eval (MME.TensorObj.diagObj K d q) = P.scale * Real.log (q : ℝ) :=
  (price_basics.1 K hd P).2.2.2.2.2.1 q hq

private lemma price_eval_sum_bound {K : Type} [Field K] {d : ℕ} {hd : 1 < d} (P : Price K d hd)
    (n : Fin d → ℕ) {m : ℕ} (hm : 0 < m)
    (f : Fin m → PiTensorProduct K (finSpace K n)) (B : ℝ)
    (hsum : (∑ j : Fin m, f j) ≠ 0)
    (hb : ∀ j : Fin m, f j ≠ 0 → P.eval (mkFinObj K n (f j)) ≤ B) :
    P.eval (mkFinObj K n (∑ j : Fin m, f j)) ≤ B + P.scale * Real.log (m : ℝ) :=
  (price_basics.1 K hd P).2.2.2.2.2.2 n hm f B hsum hb

private lemma price_eval_add_scale {K : Type} [Field K] {d : ℕ} {hd : 1 < d}
    (H : ScalePrice K d hd) {X Y : MME.TensorObj K d} (hX : X.t ≠ 0) (hY : Y.t ≠ 0) :
    Price.eval (some H) (MME.TensorObj.add X Y) =
      H.scale * Real.log (Real.exp (Price.eval (some H) X / H.scale) +
        Real.exp (Price.eval (some H) Y / H.scale)) :=
  price_basics.2.1 K hd H X Y hX hY

private lemma price_dist_nonneg {K : Type} [Field K] {d : ℕ} {hd : 1 < d} (P : Price K d hd)
    (i j : Fin d) : 0 ≤ P.dist i j :=
  (price_basics.2.2.1 K hd P).2.1 i j

private lemma price_dist_le_scale {K : Type} [Field K] {d : ℕ} {hd : 1 < d} (P : Price K d hd)
    (i j : Fin d) : P.dist i j ≤ P.scale :=
  (price_basics.2.2.1 K hd P).2.2.2.2.1 i j

private lemma price_eval_edge {K : Type} [Field K] {d : ℕ} {hd : 1 < d} (P : Price K d hd)
    (i j : Fin d) {q : ℕ} (hq : 0 < q) :
    P.eval (edgeObj K d i j q) = P.dist i j * Real.log (q : ℝ) :=
  (price_basics.2.2.1 K hd P).2.2.2.2.2 i j q hq

private lemma restrict_nonzero {K : Type} [Field K] {d : ℕ} {X Y : MME.TensorObj K d}
    (h : MME.TensorObj.Restrict X Y) (hX : X.t ≠ 0) : Y.t ≠ 0 := by
  obtain ⟨f, hf⟩ := h
  intro hY
  apply hX
  rw [← hf, hY, map_zero]

private lemma price_eval_congr_iso {K : Type} [Field K] {d : ℕ} {hd : 1 < d} (P : Price K d hd)
    {X Y : MME.TensorObj K d} (h : MME.TensorObj.Isomorphic X Y) (hX : X.t ≠ 0) :
    Y.t ≠ 0 ∧ P.eval X = P.eval Y := by
  have hY : Y.t ≠ 0 := restrict_nonzero h.1 hX
  exact ⟨hY, le_antisymm (price_eval_mono P h.1 hX) (price_eval_mono P h.2 hY)⟩

/-- Mode-wise linear equivalence between two tensor objects. -/
private structure TensorLinEquiv {K : Type} [Field K] {d : ℕ}
    (X Y : MME.TensorObj K d) where
  equiv : ∀ s : Fin d, X.V s ≃ₗ[K] Y.V s
  map_t : PiTensorProduct.map (fun s => (equiv s).toLinearMap) X.t = Y.t

private def TensorLinEquiv.refl {K : Type} [Field K] {d : ℕ} (X : MME.TensorObj K d) :
    TensorLinEquiv X X where
  equiv _ := LinearEquiv.refl K _
  map_t := by
    rw [show (fun s => (LinearEquiv.refl K (X.V s)).toLinearMap) =
      (fun _ => LinearMap.id) from rfl, PiTensorProduct.map_id]; rfl

private def TensorLinEquiv.symm {K : Type} [Field K] {d : ℕ} {X Y : MME.TensorObj K d}
    (e : TensorLinEquiv X Y) : TensorLinEquiv Y X where
  equiv s := (e.equiv s).symm
  map_t := by
    rw [← e.map_t, ← LinearMap.comp_apply, ← PiTensorProduct.map_comp]
    have hcomp : (fun s => (e.equiv s).symm.toLinearMap ∘ₗ (e.equiv s).toLinearMap) =
        fun _ => LinearMap.id := by
      funext s; ext x; simp
    rw [hcomp, PiTensorProduct.map_id]; rfl

private def TensorLinEquiv.trans {K : Type} [Field K] {d : ℕ} {X Y Z : MME.TensorObj K d}
    (e1 : TensorLinEquiv X Y) (e2 : TensorLinEquiv Y Z) : TensorLinEquiv X Z where
  equiv s := (e1.equiv s).trans (e2.equiv s)
  map_t := by
    have hcomp : (fun s => ((e1.equiv s).trans (e2.equiv s)).toLinearMap) =
        fun s => (e2.equiv s).toLinearMap ∘ₗ (e1.equiv s).toLinearMap := by
      funext s; rfl
    rw [hcomp, PiTensorProduct.map_comp, LinearMap.comp_apply, e1.map_t, e2.map_t]

private lemma TensorLinEquiv.toIsomorphic {K : Type} [Field K] {d : ℕ} {X Y : MME.TensorObj K d}
    (e : TensorLinEquiv X Y) : MME.TensorObj.Isomorphic X Y :=
  ⟨⟨fun s => (e.equiv s).symm.toLinearMap, e.symm.map_t⟩,
   ⟨fun s => (e.equiv s).toLinearMap, e.map_t⟩⟩

private lemma TensorLinEquiv.nonzero_iff {K : Type} [Field K] {d : ℕ} {X Y : MME.TensorObj K d}
    (e : TensorLinEquiv X Y) : X.t ≠ 0 ↔ Y.t ≠ 0 :=
  ⟨restrict_nonzero e.toIsomorphic.1, restrict_nonzero e.toIsomorphic.2⟩

/-- Explicit coordinate tensor object indexed by arbitrary finite types `α s`. -/
@[reducible]
private noncomputable def piTensorObj (K : Type) [Field K] {d : ℕ}
    (α : Fin d → Type) [∀ s, Fintype (α s)]
    (c : (∀ s : Fin d, α s) → K) : MME.TensorObj K d where
  V s := α s → K
  acg _ := inferInstance
  mod _ := inferInstance
  fin _ := inferInstance
  t := ∑ idx : ∀ s : Fin d, α s,
    c idx • tprod K (s := fun s => α s → K) (fun s => Pi.single (idx s) (1 : K))

private lemma piTensorObj_t_eq_zero_iff {K : Type} [Field K] {d : ℕ}
    (α : Fin d → Type) [∀ s, Fintype (α s)] (c : (∀ s : Fin d, α s) → K) :
    (piTensorObj K α c).t = 0 ↔ ∀ idx, c idx = 0 := by
  let b := Basis.piTensorProduct (fun s : Fin d => Pi.basisFun K (α s))
  have hb : (piTensorObj K α c).t = ∑ idx : ∀ s : Fin d, α s, c idx • b idx := by
    change (∑ idx : ∀ s : Fin d, α s,
      c idx • tprod K (s := fun s => α s → K) (fun s => Pi.single (idx s) (1 : K))) = _
    refine Finset.sum_congr rfl fun idx _ => ?_
    congr 1
    simp [b, Basis.piTensorProduct_apply, Pi.basisFun_apply]
  rw [hb]
  constructor
  · intro h idx
    have hr := congrArg (fun v => b.repr v idx) h
    simp only [map_sum, map_smul, Module.Basis.repr_self, Finsupp.coe_finsetSum, Finsupp.coe_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finsupp.single_apply, map_zero,
      Finsupp.coe_zero, Pi.zero_apply] at hr
    simpa using hr
  · intro h
    simp only [h, zero_smul, Finset.sum_const_zero]

private lemma piTensorObj_t_eq_iff {K : Type} [Field K] {d : ℕ}
    (α : Fin d → Type) [∀ s, Fintype (α s)] (c₁ c₂ : (∀ s : Fin d, α s) → K) :
    (piTensorObj K α c₁).t = (piTensorObj K α c₂).t ↔ ∀ idx, c₁ idx = c₂ idx := by
  have hsub : (piTensorObj K α (fun idx => c₁ idx - c₂ idx)).t =
      (piTensorObj K α c₁).t - (piTensorObj K α c₂).t := by
    dsimp only [piTensorObj]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun idx _ => ?_
    rw [sub_eq_add_neg, add_smul, neg_smul, ← sub_eq_add_neg]
  rw [← sub_eq_zero, ← hsub, piTensorObj_t_eq_zero_iff]
  exact forall_congr' fun _ => sub_eq_zero

private lemma piTensorObj_t_ne_zero_iff {K : Type} [Field K] {d : ℕ}
    (α : Fin d → Type) [∀ s, Fintype (α s)] (c : (∀ s : Fin d, α s) → K) :
    (piTensorObj K α c).t ≠ 0 ↔ ∃ idx, c idx ≠ 0 := by
  rw [ne_eq, piTensorObj_t_eq_zero_iff, not_forall]

/-- Linear map `(β → K) →ₗ[K] (α → K)` specified by a matrix `M : β → α → K`. -/
private noncomputable def matrixLinearMap {K : Type} [Field K] {α β : Type} [Fintype β]
    (M : β → α → K) : (β → K) →ₗ[K] (α → K) where
  toFun v a := ∑ b : β, v b * M b a
  map_add' u v := by ext a; simp [add_mul, Finset.sum_add_distrib]
  map_smul' c v := by ext a; simp [mul_assoc, Finset.mul_sum]

private lemma matrixLinearMap_single {K : Type} [Field K] {α β : Type} [Fintype α] [Fintype β]
    (M : β → α → K) (b : β) :
    matrixLinearMap M (Pi.single b (1 : K)) = ∑ a : α, M b a • Pi.single a (1 : K) := by
  ext a
  simp [matrixLinearMap, Pi.single_apply]

private lemma piTensorObj_map_matrices {K : Type} [Field K] {d : ℕ}
    (α β : Fin d → Type) [∀ s, Fintype (α s)] [∀ s, Fintype (β s)]
    (M : ∀ s : Fin d, β s → α s → K) (c : (∀ s, β s) → K) :
    PiTensorProduct.map (fun s => matrixLinearMap (M s)) (piTensorObj K β c).t =
      (piTensorObj K α (fun idx_α => ∑ idx_β : ∀ s, β s,
        c idx_β * ∏ s : Fin d, M s (idx_β s) (idx_α s))).t := by
  simp only [map_sum, map_smul, PiTensorProduct.map_tprod]
  have hsingle : ∀ idx_β : ∀ s, β s,
      tprod K (fun s => matrixLinearMap (M s) (Pi.single (idx_β s) (1 : K))) =
      ∑ idx_α : ∀ s, α s, (∏ s : Fin d, M s (idx_β s) (idx_α s)) •
        tprod K (s := fun s => α s → K) (fun s => Pi.single (idx_α s) (1 : K)) := by
    intro idx_β
    have h1 : (fun s => matrixLinearMap (M s) (Pi.single (idx_β s) (1 : K))) =
        fun s => ∑ a : α s, M s (idx_β s) a • Pi.single a (1 : K) := by
      funext s; exact matrixLinearMap_single (M s) (idx_β s)
    rw [h1, MultilinearMap.map_sum_finset]
    refine Finset.sum_congr rfl fun idx_α _ => ?_
    exact MultilinearMap.map_smul_univ (tprod K) _ _
  simp_rw [hsingle, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun idx_α _ => ?_
  rw [Finset.sum_smul]

private lemma piTensorObj_restrict_of_matrices {K : Type} [Field K] {d : ℕ}
    (α β : Fin d → Type) [∀ s, Fintype (α s)] [∀ s, Fintype (β s)]
    (c₁ : (∀ s, α s) → K) (c₂ : (∀ s, β s) → K)
    (M : ∀ s : Fin d, β s → α s → K)
    (h : ∀ idx_α, c₁ idx_α = ∑ idx_β : ∀ s, β s, c₂ idx_β * ∏ s : Fin d, M s (idx_β s) (idx_α s)) :
    MME.TensorObj.Restrict (piTensorObj K α c₁) (piTensorObj K β c₂) := by
  refine ⟨fun s => matrixLinearMap (M s), ?_⟩
  rw [piTensorObj_map_matrices]
  rw [piTensorObj_t_eq_iff]
  intro idx_α; exact (h idx_α).symm

/-- Reindex a `piTensorObj` along mode-wise bijections `e : ∀ s, α s ≃ β s`. -/
private noncomputable def piTensorObj_reindex {K : Type} [Field K] {d : ℕ}
    (α β : Fin d → Type) [∀ s, Fintype (α s)] [∀ s, Fintype (β s)]
    (e : ∀ s : Fin d, α s ≃ β s) (c : (∀ s, α s) → K) :
    TensorLinEquiv (piTensorObj K α c)
      (piTensorObj K β (fun idx => c (fun s => (e s).symm (idx s)))) where
  equiv s := LinearEquiv.funCongrLeft K K (e s).symm
  map_t := by
    simp only [map_sum, map_smul, PiTensorProduct.map_tprod]
    refine Fintype.sum_equiv (Equiv.piCongrRight e) _ _ fun idx => ?_
    congr 1
    · congr 1; funext s; simp
    · congr 1; funext s; ext b
      simp [LinearEquiv.funCongrLeft, Pi.single_apply, Equiv.symm_apply_eq]

private noncomputable def coordTensor_equiv_piTensorObj {K : Type} [Field K] {d : ℕ}
    (n : Fin d → ℕ) (c : (∀ s : Fin d, Fin (n s)) → K) :
    TensorLinEquiv (coordTensor K n c) (piTensorObj K (fun s => Fin (n s)) c) where
  equiv _ := LinearEquiv.refl K _
  map_t := by
    change PiTensorProduct.map (fun _ => LinearMap.id) (coordTensor K n c).t = _
    rw [PiTensorProduct.map_id, LinearMap.id_apply]
    change (∑ idx : ∀ s : Fin d, Fin (n s), c idx • tprod K (s := fun s => Fin (n s) → K)
        (fun s => Pi.single (idx s) (1 : K))) =
      (∑ idx : ∀ s : Fin d, Fin (n s), c idx • tprod K (s := fun s => Fin (n s) → K)
        (fun s => @Pi.single (Fin (n s)) (fun _ => K) _ (Classical.decEq _) (idx s) (1 : K)))
    refine Finset.sum_congr rfl fun idx _ => ?_
    congr 1; congr 1; funext s; ext a
    simp [Pi.single_apply]

private noncomputable def cauchyTensorObj_equiv_piTensorObj {K : Type} [Field K] {k : ℕ}
    (z : Fin k → K) (m : Fin k → ℕ) :
    TensorLinEquiv (cauchyTensorObj K z m)
      (piTensorObj K (fun s => StrictPart (m s))
        (fun I => pfaffianList (cauchyPairEntry z) (cauchyVerts I))) where
  equiv _ := LinearEquiv.refl K _
  map_t := by
    change PiTensorProduct.map (fun _ => LinearMap.id) (cauchyTensorObj K z m).t = _
    rw [PiTensorProduct.map_id, LinearMap.id_apply]
    show (∑ idx : ∀ s : Fin k, StrictPart (m s),
        pfaffianList (cauchyPairEntry z) (cauchyVerts idx) •
          tprod K (s := fun s => StrictPart (m s) → K) (fun s => Pi.single (idx s) (1 : K))) =
      (∑ idx : ∀ s : Fin k, StrictPart (m s),
        pfaffianList (cauchyPairEntry z) (cauchyVerts idx) •
          tprod K (s := fun s => StrictPart (m s) → K)
            (fun s => @Pi.single (StrictPart (m s)) (fun _ => K) _ (Classical.decEq _) (idx s) (1 : K)))
    refine Finset.sum_congr rfl fun idx _ => ?_
    congr 1; congr 1; funext s; ext a
    simp [Pi.single_apply]

private noncomputable def piTensorObj_equiv_coordTensor {K : Type} [Field K] {d : ℕ}
    (α : Fin d → Type) [∀ s, Fintype (α s)] (c : (∀ s, α s) → K) :
    TensorLinEquiv (piTensorObj K α c)
      (coordTensor K (fun s => Fintype.card (α s))
        (fun idx => c (fun s => (Fintype.equivFin (α s)).symm (idx s)))) :=
  (piTensorObj_reindex α (fun s => Fin (Fintype.card (α s))) (fun s => Fintype.equivFin (α s)) c).trans
    (coordTensor_equiv_piTensorObj _ _).symm

private lemma price_eval_piTensorObj_sum_bound {K : Type} [Field K] {d : ℕ} {hd : 1 < d}
    (P : Price K d hd) (α : Fin d → Type) [∀ s, Fintype (α s)]
    {m : ℕ} (hm : 0 < m) (c : Fin m → (∀ s, α s) → K) (B : ℝ)
    (hsum : (piTensorObj K α (fun idx => ∑ j : Fin m, c j idx)).t ≠ 0)
    (hb : ∀ j : Fin m, (piTensorObj K α (c j)).t ≠ 0 → P.eval (piTensorObj K α (c j)) ≤ B) :
    P.eval (piTensorObj K α (fun idx => ∑ j : Fin m, c j idx)) ≤
      B + P.scale * Real.log (m : ℝ) := by
  let n : Fin d → ℕ := fun s => Fintype.card (α s)
  let e : ∀ s, α s ≃ Fin (n s) := fun s => Fintype.equivFin (α s)
  let f : Fin m → PiTensorProduct K (finSpace K n) :=
    fun j => (coordTensor K n (fun idx => c j (fun s => (e s).symm (idx s)))).t
  have hsum_eq : (∑ j : Fin m, f j) =
      (coordTensor K n (fun idx => ∑ j : Fin m, c j (fun s => (e s).symm (idx s)))).t := by
    simp only [f, coordTensor, mkFinObj]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun idx _ => ?_
    rw [← Finset.sum_smul]
  have hiso_sum := piTensorObj_equiv_coordTensor (K := K) α (fun idx => ∑ j : Fin m, c j idx)
  have hsum_ne : (∑ j : Fin m, f j) ≠ 0 := by
    rw [hsum_eq]
    exact hiso_sum.nonzero_iff.mp hsum
  have hb' : ∀ j : Fin m, f j ≠ 0 → P.eval (mkFinObj K n (f j)) ≤ B := by
    intro j hj
    have hiso_j := piTensorObj_equiv_coordTensor (K := K) α (c j)
    have hcj : (piTensorObj K α (c j)).t ≠ 0 := hiso_j.nonzero_iff.mpr hj
    have heq := (price_eval_congr_iso P hiso_j.toIsomorphic hcj).2
    have hmk : mkFinObj K n (f j) =
        coordTensor K n (fun idx => c j (fun s => (e s).symm (idx s))) := rfl
    rw [hmk, ← heq]
    exact hb j hcj
  have hmain := price_eval_sum_bound P n hm f B hsum_ne hb'
  have heq_sum := (price_eval_congr_iso P hiso_sum.toIsomorphic hsum).2
  have hmk_sum : mkFinObj K n (∑ j : Fin m, f j) =
      coordTensor K n (fun idx => ∑ j : Fin m, c j (fun s => (e s).symm (idx s))) := by
    rw [hsum_eq]; rfl
  rw [heq_sum, ← hmk_sum]
  exact hmain

private lemma piTensorObj_smul_iso {K : Type} [Field K] {d : ℕ} (hd : 0 < d)
    (α : Fin d → Type) [∀ s, Fintype (α s)] (c : (∀ s, α s) → K) {a : K} (ha : a ≠ 0) :
    MME.TensorObj.Isomorphic (piTensorObj K α (fun idx => a * c idx)) (piTensorObj K α c) := by
  let s0 : Fin d := ⟨0, hd⟩
  have hmap : ∀ (u : K) (c' : (∀ s, α s) → K),
      PiTensorProduct.map
        (fun s : Fin d => if s = s0 then u • (LinearMap.id : (α s → K) →ₗ[K] (α s → K))
          else LinearMap.id)
        (piTensorObj K α c').t =
      (piTensorObj K α (fun idx => u * c' idx)).t := by
    intro u c'
    simp only [map_sum, map_smul, PiTensorProduct.map_tprod]
    refine Finset.sum_congr rfl fun idx _ => ?_
    have h1 : (fun s : Fin d =>
        (if s = s0 then u • (LinearMap.id : (α s → K) →ₗ[K] (α s → K)) else LinearMap.id)
          (Pi.single (idx s) (1 : K))) =
        Function.update (fun s => (Pi.single (idx s) (1 : K) : α s → K))
          s0 (u • (Pi.single (idx s0) (1 : K) : α s0 → K)) := by
      funext s; by_cases hs : s = s0
      · subst hs; simp
      · simp [hs]
    rw [h1, MultilinearMap.map_update_smul, Function.update_eq_self, smul_smul, mul_comm]
  constructor
  · exact ⟨fun s => if s = s0 then a • (LinearMap.id : (α s → K) →ₗ[K] (α s → K)) else LinearMap.id,
      hmap a c⟩
  · refine ⟨fun s => if s = s0 then a⁻¹ • (LinearMap.id : (α s → K) →ₗ[K] (α s → K)) else LinearMap.id, ?_⟩
    rw [hmap a⁻¹ (fun idx => a * c idx), piTensorObj_t_eq_iff]
    intro idx; simp [inv_mul_cancel_left₀ ha]

/-- Functoriality of `MME.TensorObj.kron` under `TensorLinEquiv`. -/
private noncomputable def TensorLinEquiv.kron {K : Type} [Field K] {d : ℕ}
    {X₁ Y₁ X₂ Y₂ : MME.TensorObj K d}
    (e₁ : TensorLinEquiv X₁ Y₁) (e₂ : TensorLinEquiv X₂ Y₂) :
    TensorLinEquiv (MME.TensorObj.kron X₁ X₂) (MME.TensorObj.kron Y₁ Y₂) where
  equiv s := TensorProduct.congr (e₁.equiv s) (e₂.equiv s)
  map_t := by
    change PiTensorProduct.map (fun s => TensorProduct.map (e₁.equiv s).toLinearMap (e₂.equiv s).toLinearMap)
      (MME.interchange X₁.t X₂.t) = MME.interchange Y₁.t Y₂.t
    rw [← e₁.map_t, ← e₂.map_t]
    have haux : ∀ (t₁ : PiTensorProduct K X₁.V) (t₂ : PiTensorProduct K X₂.V),
        PiTensorProduct.map (fun s => TensorProduct.map (e₁.equiv s).toLinearMap (e₂.equiv s).toLinearMap)
          (MME.interchange t₁ t₂) =
        MME.interchange (PiTensorProduct.map (fun s => (e₁.equiv s).toLinearMap) t₁)
          (PiTensorProduct.map (fun s => (e₂.equiv s).toLinearMap) t₂) := by
      intro t₁
      induction t₁ using PiTensorProduct.induction_on with
      | smul_tprod r v₁ =>
        intro t₂
        induction t₂ using PiTensorProduct.induction_on with
        | smul_tprod r₂ v₂ =>
          simp only [map_smul, LinearMap.smul_apply, MME.interchange, PiTensorProduct.lift.tprod,
            MME.interchangeOuter, MME.interchangeInner, MultilinearMap.coe_mk,
            PiTensorProduct.map_tprod, TensorProduct.map_tmul]
        | add x y hx hy => simp only [map_add, hx, hy]
      | add x y hx hy =>
        intro t₂
        simp only [map_add, LinearMap.add_apply, hx, hy]
    exact haux X₁.t X₂.t

/-- Linear equivalence `((α → K) ⊗[K] (β → K)) ≃ₗ[K] (α × β → K)` sending
`Pi.single a 1 ⊗ₜ Pi.single b 1 ↦ Pi.single (a, b) 1`. -/
private noncomputable def funTensorEquivProd {K : Type} [Field K] (α β : Type)
    [Fintype α] [Fintype β] :
    ((α → K) ⊗[K] (β → K)) ≃ₗ[K] (α × β → K) :=
  LinearEquiv.ofLinearMap
    (TensorProduct.lift
      { toFun := fun u =>
          { toFun := fun v p => u p.1 * v p.2
            map_add' := fun v₁ v₂ => by ext p; simp [mul_add]
            map_smul' := fun c v => by ext p; simp [mul_left_comm] }
        map_add' := fun u₁ u₂ => by ext v p; simp [add_mul]
        map_smul' := fun c u => by ext v p; simp [mul_assoc] })
    { toFun := fun w => ∑ p : α × β, w p • (Pi.single p.1 (1 : K) ⊗ₜ[K] Pi.single p.2 (1 : K))
      map_add' := fun w₁ w₂ => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c w => by simp [mul_smul, Finset.smul_sum] }
    (by
      apply LinearMap.ext; intro w; ext ⟨a, b⟩
      simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.coe_mk, AddHom.coe_mk,
        map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        TensorProduct.lift.tmul, Pi.single_apply]
      rw [Finset.sum_eq_single (a, b)]
      · simp
      · intro ⟨a', b'⟩ _ hne
        by_cases ha : a = a'
        · subst ha
          have hb : b ≠ b' := fun h => hne (by rw [h])
          simp [hb]
        · simp [ha]
      · intro h; exact absurd (Finset.mem_univ _) h)
    (by
      apply TensorProduct.ext'
      intro u v
      have hu : u = ∑ a : α, u a • Pi.single a (1 : K) := by
        ext a; simp [Pi.single_apply]
      have hv : v = ∑ b : β, v b • Pi.single b (1 : K) := by
        ext b; simp [Pi.single_apply]
      conv_rhs => rw [hu, hv]
      simp only [LinearMap.comp_apply, LinearMap.id_apply, TensorProduct.lift.tmul,
        LinearMap.coe_mk, AddHom.coe_mk, TensorProduct.sum_tmul, TensorProduct.tmul_sum,
        TensorProduct.smul_tmul', TensorProduct.tmul_smul]
      rw [Fintype.sum_prod_type]
      dsimp only
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [mul_comm, ← smul_smul, TensorProduct.smul_tmul'])

private lemma funTensorEquivProd_single {K : Type} [Field K] {α β : Type}
    [Fintype α] [Fintype β] (a : α) (b : β) :
    funTensorEquivProd α β (Pi.single a (1 : K) ⊗ₜ[K] Pi.single b (1 : K)) =
      Pi.single (a, b) (1 : K) := by
  ext ⟨a', b'⟩
  change ((Pi.single a (1 : K) : α → K) a') * ((Pi.single b (1 : K) : β → K) b') =
    (Pi.single (a, b) (1 : K) : α × β → K) (a', b')
  simp only [Pi.single_apply, Prod.mk.injEq]
  by_cases ha : a' = a <;> by_cases hb : b' = b <;> simp [ha, hb]

/-- Mode-wise linear equivalence for `kron (piTensorObj α c₁) (piTensorObj β c₂)`. -/
private noncomputable def kron_piTensorObj_equiv {K : Type} [Field K] {d : ℕ}
    (α β : Fin d → Type) [∀ s, Fintype (α s)] [∀ s, Fintype (β s)]
    (c₁ : (∀ s, α s) → K) (c₂ : (∀ s, β s) → K) :
    TensorLinEquiv (MME.TensorObj.kron (piTensorObj K α c₁) (piTensorObj K β c₂))
      (piTensorObj K (fun s => α s × β s)
        (fun idx => c₁ (fun s => (idx s).1) * c₂ (fun s => (idx s).2))) where
  equiv s := funTensorEquivProd (α s) (β s)
  map_t := by
    change PiTensorProduct.map (fun s => (funTensorEquivProd (α s) (β s)).toLinearMap)
      (MME.interchange (piTensorObj K α c₁).t (piTensorObj K β c₂).t) = _
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
      MME.interchange, PiTensorProduct.lift.tprod, MME.interchangeOuter, MME.interchangeInner,
      MultilinearMap.coe_mk, PiTensorProduct.map_tprod]
    simp_rw [LinearEquiv.coe_coe, funTensorEquivProd_single, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm, ← Fintype.sum_prod_type']
    let e : ((∀ s, α s) × (∀ s, β s)) ≃ (∀ s, α s × β s) :=
      { toFun := fun p s => (p.1 s, p.2 s)
        invFun := fun f => (fun s => (f s).1, fun s => (f s).2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    refine Fintype.sum_equiv e _ _ fun p => ?_
    congr 1
    · exact mul_comm _ _
    · congr 1; funext s; ext x; simp [e, Pi.single_apply]

/-- Mode-wise linear equivalence `oneObj ≃ piTensorObj (fun _ => PUnit) (fun _ => 1)`. -/
private noncomputable def oneObj_equiv_piTensorObj (K : Type) [Field K] {d : ℕ} :
    TensorLinEquiv (MME.TensorObj.oneObj (K := K) (d := d))
      (piTensorObj K (fun _ => PUnit) (fun _ => 1)) where
  equiv _ := (LinearEquiv.funUnique PUnit K K).symm
  map_t := by
    change PiTensorProduct.map (fun _ => (LinearEquiv.funUnique PUnit K K).symm.toLinearMap)
      (tprod K (fun _ => (1 : K))) = _
    rw [PiTensorProduct.map_tprod]
    have huniq : (Finset.univ : Finset (∀ _ : Fin d, PUnit)) = {fun _ => PUnit.unit} := by
      ext f; simp
    dsimp only [piTensorObj]
    rw [huniq, Finset.sum_singleton, one_smul]
    congr 1; funext s; ext u; cases u; simp [LinearEquiv.funUnique]

/-- Mode-wise linear equivalence for `l.foldr (fun i acc => kron (T i) acc) oneObj`. -/
private noncomputable def list_foldr_kron_piTensorObj_equiv {K : Type} [Field K] {d : ℕ} {ι : Type}
    (α : ι → Fin d → Type) [∀ i s, Fintype (α i s)]
    (c : ∀ i : ι, (∀ s : Fin d, α i s) → K) :
    ∀ (l : List ι),
      TensorLinEquiv
        (l.foldr (fun i acc => MME.TensorObj.kron (piTensorObj K (α i) (c i)) acc)
          MME.TensorObj.oneObj)
        (piTensorObj K (fun s => ∀ r : Fin l.length, α (l[r.1]) s)
          (fun idx => ∏ r : Fin l.length, c (l[r.1]) (fun s => idx s r)))
  | [] =>
      (oneObj_equiv_piTensorObj K).trans <|
        piTensorObj_reindex (fun _ => PUnit) (fun s => ∀ r : Fin 0, α (([] : List ι)[r.1]) s)
          (fun _ => { toFun := fun _ r => Fin.elim0 r
                      invFun := fun _ => PUnit.unit
                      left_inv := fun _ => rfl
                      right_inv := fun f => funext fun r => Fin.elim0 r }) (fun _ => 1)
  | a :: rest =>
      let ih := list_foldr_kron_piTensorObj_equiv α c rest
      let step1 := (TensorLinEquiv.refl (piTensorObj K (α a) (c a))).kron ih
      let step2 := kron_piTensorObj_equiv (α a) (fun s => ∀ r : Fin rest.length, α (rest[r.1]) s)
        (c a) (fun idx => ∏ r : Fin rest.length, c (rest[r.1]) (fun s => idx s r))
      let e_s (s : Fin d) :
          (α a s × (∀ r : Fin rest.length, α (rest[r.1]) s)) ≃
          (∀ r : Fin (a :: rest).length, α ((a :: rest)[r.1]) s) :=
        { toFun := fun p r => Fin.cases p.1 p.2 r
          invFun := fun f => (f 0, fun r => f r.succ)
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun f => by
            funext r
            refine Fin.cases ?_ ?_ r
            · rfl
            · intro i; rfl }
      have hcoef : (fun idx : ∀ s : Fin d, ∀ r : Fin (a :: rest).length, α ((a :: rest)[r.1]) s =>
          c a (fun s => ((e_s s).symm (idx s)).1) *
            ∏ r : Fin rest.length, c (rest[r.1]) (fun s => ((e_s s).symm (idx s)).2 r)) =
          (fun idx => ∏ r : Fin (a :: rest).length, c ((a :: rest)[r.1]) (fun s => idx s r)) := by
        funext idx
        change c a (fun s => idx s 0) *
            ∏ r : Fin rest.length, c (rest[r.1]) (fun s => idx s r.succ) =
          ∏ r : Fin (rest.length + 1), c ((a :: rest)[r.1]) (fun s => idx s r)
        rw [Fin.prod_univ_succ]
        rfl
      let step3 := piTensorObj_reindex (K := K)
        (fun s => α a s × (∀ r : Fin rest.length, α (rest[r.1]) s))
        (fun s => ∀ r : Fin (a :: rest).length, α ((a :: rest)[r.1]) s)
        e_s
        (fun idx => c a (fun s => (idx s).1) * ∏ r : Fin rest.length, c (rest[r.1]) (fun s => (idx s).2 r))
      (step1.trans step2).trans (hcoef ▸ step3)

/-- Mode-wise linear equivalence for `kronPow (piTensorObj α c) n`. -/
private noncomputable def kronPow_piTensorObj_equiv {K : Type} [Field K] {d : ℕ}
    (α : Fin d → Type) [∀ s, Fintype (α s)] (c : (∀ s, α s) → K) :
    ∀ n : ℕ,
      TensorLinEquiv (kronPow (piTensorObj K α c) n)
        (piTensorObj K (fun s => Fin n → α s)
          (fun idx => ∏ q : Fin n, c (fun s => idx s q)))
  | 0 =>
      (oneObj_equiv_piTensorObj K).trans <|
        piTensorObj_reindex (fun _ => PUnit) (fun s => Fin 0 → α s)
          (fun _ => { toFun := fun _ r => Fin.elim0 r
                      invFun := fun _ => PUnit.unit
                      left_inv := fun _ => rfl
                      right_inv := fun f => funext fun r => Fin.elim0 r }) (fun _ => 1)
  | n + 1 =>
      let ih := kronPow_piTensorObj_equiv α c n
      let step1 := ih.kron (TensorLinEquiv.refl (piTensorObj K α c))
      let step2 := kron_piTensorObj_equiv (fun s => Fin n → α s) α
        (fun idx => ∏ q : Fin n, c (fun s => idx s q)) c
      let e_s (s : Fin d) : ((Fin n → α s) × α s) ≃ (Fin (n + 1) → α s) :=
        { toFun := fun p => Fin.snoc p.1 p.2
          invFun := fun f => (Fin.init f, f (Fin.last n))
          left_inv := fun ⟨g, x⟩ => by
            ext i
            · simp [Fin.init, Fin.snoc]
            · simp [Fin.snoc]
          right_inv := fun f => by
            funext i
            refine Fin.lastCases ?_ ?_ i <;> simp [Fin.init, Fin.snoc] }
      have hcoef : (fun idx : ∀ s, Fin (n + 1) → α s =>
          (∏ q : Fin n, c (fun s => ((e_s s).symm (idx s)).1 q)) *
            c (fun s => ((e_s s).symm (idx s)).2)) =
          (fun idx => ∏ q : Fin (n + 1), c (fun s => idx s q)) := by
        funext idx
        rw [Fin.prod_univ_castSucc]
        rfl
      (step1.trans step2).trans <|
        hcoef ▸ piTensorObj_reindex (fun s => (Fin n → α s) × α s) (fun s => Fin (n + 1) → α s) e_s _

/-- Mode-wise linear equivalence for `kronPow` of any `TensorLinEquiv`. -/
private noncomputable def TensorLinEquiv.kronPow {K : Type} [Field K] {d : ℕ}
    {X Y : MME.TensorObj K d} (e : TensorLinEquiv X Y) :
    ∀ n : ℕ, TensorLinEquiv (kronPow X n) (kronPow Y n)
  | 0 => TensorLinEquiv.refl MME.TensorObj.oneObj
  | n + 1 => (e.kronPow n).kron e

/-- `applyClosure` transfers along a mode-wise linear equivalence `X ≃ Y`. -/
private noncomputable def applyClosure_equiv_of_linEquiv {K : Type} [Field K] {d : ℕ}
    {X Y : MME.TensorObj K (d + 1)} (e : TensorLinEquiv X Y)
    (ξ : ∀ r : Fin 1, X.V (Fin.natAdd d r) →ₗ[K] K) :
    let ξ' : ∀ r : Fin 1, Y.V (Fin.natAdd d r) →ₗ[K] K :=
      fun r => ξ r ∘ₗ (e.equiv (Fin.natAdd d r)).symm.toLinearMap
    TensorLinEquiv (applyClosure X ξ) (applyClosure Y ξ') := by
  intro ξ'
  refine
    { equiv := fun i => e.equiv (Fin.castAdd 1 i)
      map_t := ?_ }
  change PiTensorProduct.map (fun i => (e.equiv (Fin.castAdd 1 i)).toLinearMap)
    (PiTensorProduct.lift (closureMultilinear X ξ) X.t) =
    PiTensorProduct.lift (closureMultilinear Y ξ') Y.t
  rw [← e.map_t]
  have haux : ∀ t : PiTensorProduct K X.V,
      PiTensorProduct.map (fun i => (e.equiv (Fin.castAdd 1 i)).toLinearMap)
        (PiTensorProduct.lift (closureMultilinear X ξ) t) =
      PiTensorProduct.lift (closureMultilinear Y ξ')
        (PiTensorProduct.map (fun s => (e.equiv s).toLinearMap) t) := by
    intro t
    induction t using PiTensorProduct.induction_on with
    | smul_tprod r v =>
      simp only [map_smul, PiTensorProduct.lift.tprod, PiTensorProduct.map_tprod,
        closureMultilinear, MultilinearMap.coe_mk]
      congr 1
      have hprod : (∏ j : Fin 1, ξ' j ((e.equiv (Fin.natAdd d j)).toLinearMap (v (Fin.natAdd d j)))) =
          ∏ j : Fin 1, ξ j (v (Fin.natAdd d j)) := by
        refine Finset.prod_congr rfl fun j _ => ?_
        simp [ξ']
      rw [hprod]
    | add x y hx hy => simp only [map_add, hx, hy]
  exact haux X.t

/-- Explicit formula for `applyClosure` on a `piTensorObj`. -/
private noncomputable def applyClosure_piTensorObj_equiv {K : Type} [Field K] {d : ℕ}
    (α : Fin (d + 1) → Type) [∀ s, Fintype (α s)]
    (c : (∀ s : Fin (d + 1), α s) → K)
    (ξ : ∀ r : Fin 1, (α (Fin.natAdd d r) → K) →ₗ[K] K) :
    TensorLinEquiv (applyClosure (piTensorObj K α c) ξ)
      (piTensorObj K (fun i : Fin d => α (Fin.castAdd 1 i))
        (fun idx_d =>
          ∑ a : α (Fin.natAdd d 0),
            ξ 0 (Pi.single a (1 : K)) *
              c (Fin.addCases (motive := fun s => α s) idx_d (fun r => by
                have hr : r = 0 := Subsingleton.elim r 0
                subst hr; exact a)))) where
  equiv i := LinearEquiv.refl K (α (Fin.castAdd 1 i) → K)
  map_t := by
    change PiTensorProduct.map (fun _ => LinearMap.id)
      (PiTensorProduct.lift (closureMultilinear (piTensorObj K α c) ξ) (piTensorObj K α c).t) = _
    rw [PiTensorProduct.map_id, LinearMap.id_apply]
    simp only [map_sum, map_smul, PiTensorProduct.lift.tprod,
      closureMultilinear, MultilinearMap.coe_mk, Fin.prod_univ_one]
    let eSplit : (∀ s : Fin (d + 1), α s) ≃
        ((∀ i : Fin d, α (Fin.castAdd 1 i)) × α (Fin.natAdd d 0)) :=
      { toFun := fun f => (fun i => f (Fin.castAdd 1 i), f (Fin.natAdd d 0))
        invFun := fun p => Fin.addCases (motive := fun s => α s) p.1 (fun r => by
          have hr : r = 0 := Subsingleton.elim r 0; subst hr; exact p.2)
        left_inv := fun f => by
          funext s
          refine Fin.addCases (m := d) (n := 1) ?_ ?_ s
          · intro i; simp
          · intro r; have hr : r = 0 := Subsingleton.elim r 0; subst hr; simp
        right_inv := fun ⟨g, a⟩ => by
          ext i
          · simp
          · simp }
    rw [Fintype.sum_equiv eSplit _ (fun p =>
        (c (eSplit.symm p) * ξ 0 (Pi.single p.2 (1 : K))) •
          tprod K (s := fun i : Fin d => α (Fin.castAdd 1 i) → K)
            (fun i => Pi.single (p.1 i) (1 : K))) (fun idx => by
      rw [smul_smul, eSplit.symm_apply_apply]
      rfl)]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun idx_d _ => ?_
    dsimp only
    rw [← Finset.sum_smul]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [mul_comm]; rfl

/-! ### Module 2: Direct-sum lists, scale bound, shipping bound, and Cauchy parity -/

private lemma restrict_add_left {K : Type} [Field K] {d : ℕ} (hd : 0 < d)
    (X Y : MME.TensorObj K d) :
    MME.TensorObj.Restrict X (MME.TensorObj.add X Y) := by
  refine ⟨fun s => LinearMap.fst K (X.V s) (Y.V s), ?_⟩
  change PiTensorProduct.map (fun s => LinearMap.fst K (X.V s) (Y.V s))
      (PiTensorProduct.map (fun s => LinearMap.inl K (X.V s) (Y.V s)) X.t +
       PiTensorProduct.map (fun s => LinearMap.inr K (X.V s) (Y.V s)) Y.t) = X.t
  rw [map_add, ← LinearMap.comp_apply, ← LinearMap.comp_apply,
      ← PiTensorProduct.map_comp, ← PiTensorProduct.map_comp]
  have h1 : (fun s => LinearMap.fst K (X.V s) (Y.V s) ∘ₗ LinearMap.inl K (X.V s) (Y.V s)) =
      fun _ => LinearMap.id := by funext s; ext x; simp
  have h2 : PiTensorProduct.map
      (fun s => LinearMap.fst K (X.V s) (Y.V s) ∘ₗ LinearMap.inr K (X.V s) (Y.V s)) Y.t = 0 := by
    have hzero : (fun s => LinearMap.fst K (X.V s) (Y.V s) ∘ₗ LinearMap.inr K (X.V s) (Y.V s)) =
        fun _ => (0 : Y.V _ →ₗ[K] X.V _) := by funext s; ext y; simp
    rw [hzero]
    induction Y.t using PiTensorProduct.induction_on with
    | smul_tprod r v =>
      rw [map_smul, PiTensorProduct.map_tprod]
      rw [MultilinearMap.map_coord_zero _ ⟨0, hd⟩ (by simp), smul_zero]
    | add a b ha hb => rw [map_add, ha, hb, add_zero]
  rw [h1, PiTensorProduct.map_id, LinearMap.id_apply, h2, add_zero]

private lemma restrict_add_right {K : Type} [Field K] {d : ℕ} (hd : 0 < d)
    (X Y : MME.TensorObj K d) :
    MME.TensorObj.Restrict Y (MME.TensorObj.add X Y) := by
  refine ⟨fun s => LinearMap.snd K (X.V s) (Y.V s), ?_⟩
  change PiTensorProduct.map (fun s => LinearMap.snd K (X.V s) (Y.V s))
      (PiTensorProduct.map (fun s => LinearMap.inl K (X.V s) (Y.V s)) X.t +
       PiTensorProduct.map (fun s => LinearMap.inr K (X.V s) (Y.V s)) Y.t) = Y.t
  rw [map_add, ← LinearMap.comp_apply, ← LinearMap.comp_apply,
      ← PiTensorProduct.map_comp, ← PiTensorProduct.map_comp]
  have h2 : (fun s => LinearMap.snd K (X.V s) (Y.V s) ∘ₗ LinearMap.inr K (X.V s) (Y.V s)) =
      fun _ => LinearMap.id := by funext s; ext y; simp
  have h1 : PiTensorProduct.map
      (fun s => LinearMap.snd K (X.V s) (Y.V s) ∘ₗ LinearMap.inl K (X.V s) (Y.V s)) X.t = 0 := by
    have hzero : (fun s => LinearMap.snd K (X.V s) (Y.V s) ∘ₗ LinearMap.inl K (X.V s) (Y.V s)) =
        fun _ => (0 : X.V _ →ₗ[K] Y.V _) := by funext s; ext x; simp
    rw [hzero]
    induction X.t using PiTensorProduct.induction_on with
    | smul_tprod r v =>
      rw [map_smul, PiTensorProduct.map_tprod]
      rw [MultilinearMap.map_coord_zero _ ⟨0, hd⟩ (by simp), smul_zero]
    | add a b ha hb => rw [map_add, ha, hb, add_zero]
  rw [h1, h2, PiTensorProduct.map_id, LinearMap.id_apply, zero_add]

private lemma isomorphic_add_zeroObj {K : Type} [Field K] {d : ℕ} (hd : 0 < d)
    (X : MME.TensorObj K d) :
    MME.TensorObj.Isomorphic (MME.TensorObj.add X MME.TensorObj.zeroObj) X := by
  constructor
  · refine ⟨fun s => LinearMap.inl K (X.V s) PUnit, ?_⟩
    change PiTensorProduct.map (fun s => LinearMap.inl K (X.V s) PUnit) X.t =
      PiTensorProduct.map (fun s => LinearMap.inl K (X.V s) PUnit) X.t +
      PiTensorProduct.map (fun s => LinearMap.inr K (X.V s) PUnit) (0 : PiTensorProduct K _)
    rw [map_zero, add_zero]
  · exact restrict_add_left hd X MME.TensorObj.zeroObj

private lemma list_foldr_add_restrict_mem {K : Type} [Field K] {d : ℕ} (hd : 0 < d)
    {l : List (MME.TensorObj K d)} {T : MME.TensorObj K d} (hT : T ∈ l) :
    MME.TensorObj.Restrict T (l.foldr MME.TensorObj.add MME.TensorObj.zeroObj) := by
  induction l with
  | nil => cases hT
  | cons y rest ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp hT with rfl | hmem
    · exact restrict_add_left hd T _
    · exact MME.TensorObj.Restrict.trans (ih hmem) (restrict_add_right hd y _)

private lemma list_foldr_add_nonzero {K : Type} [Field K] {d : ℕ} (hd : 0 < d)
    {l : List (MME.TensorObj K d)} {T : MME.TensorObj K d} (hT : T ∈ l) (hne : T.t ≠ 0) :
    (l.foldr MME.TensorObj.add MME.TensorObj.zeroObj).t ≠ 0 :=
  restrict_nonzero (list_foldr_add_restrict_mem hd hT) hne

private lemma list_foldr_add_exp_sum {K : Type} [Field K] {d : ℕ} {hd : 1 < d}
    (H : ScalePrice K d hd) :
    ∀ (l : List (MME.TensorObj K d)), l ≠ [] → (∀ T ∈ l, T.t ≠ 0) →
      Real.exp (Price.eval (some H) (l.foldr MME.TensorObj.add MME.TensorObj.zeroObj) / H.scale) =
        (l.map (fun T => Real.exp (Price.eval (some H) T / H.scale))).sum
  | [], hne, _ => absurd rfl hne
  | [a], _, hall => by
    have ha : a.t ≠ 0 := hall a (by simp)
    have hiso := isomorphic_add_zeroObj (by omega : 0 < d) a
    have heq := (price_eval_congr_iso (some H) hiso.symm ha).2
    simp only [List.foldr_cons, List.foldr_nil, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, ← heq]
  | a :: b :: rest, _, hall => by
    have ha : a.t ≠ 0 := hall a (by simp)
    have hb : b.t ≠ 0 := hall b (by simp)
    have hrest_all : ∀ T ∈ b :: rest, T.t ≠ 0 := fun T hT => hall T (List.mem_cons_of_mem a hT)
    have hacc_ne : ((b :: rest).foldr MME.TensorObj.add MME.TensorObj.zeroObj).t ≠ 0 :=
      list_foldr_add_nonzero (by omega : 0 < d) (by simp) hb
    have hadd := price_eval_add_scale H ha hacc_ne
    have hD : 0 < H.scale := H.scale_pos
    have ih := list_foldr_add_exp_sum H (b :: rest) (by simp) hrest_all
    change Real.exp (Price.eval (some H)
      (MME.TensorObj.add a ((b :: rest).foldr MME.TensorObj.add MME.TensorObj.zeroObj)) / H.scale) =
      Real.exp (Price.eval (some H) a / H.scale) +
      ((b :: rest).map (fun T => Real.exp (Price.eval (some H) T / H.scale))).sum
    rw [hadd, mul_div_cancel_left₀ _ (ne_of_gt hD), Real.exp_log (by positivity), ih]

private lemma list_foldr_add_price_le {K : Type} [Field K] {d : ℕ} {hd : 1 < d}
    (P : Price K d hd) (l : List (MME.TensorObj K d)) (hl : l ≠ []) (B : ℝ)
    (hall : ∀ T ∈ l, T.t ≠ 0 ∧ P.eval T ≤ B) :
    (l.foldr MME.TensorObj.add MME.TensorObj.zeroObj).t ≠ 0 ∧
      P.eval (l.foldr MME.TensorObj.add MME.TensorObj.zeroObj) ≤
        B + P.scale * Real.log (l.length : ℝ) := by
  obtain ⟨T₀, rest, rfl⟩ : ∃ a r, l = a :: r := List.exists_cons_of_ne_nil hl
  have hne : ((T₀ :: rest).foldr MME.TensorObj.add MME.TensorObj.zeroObj).t ≠ 0 :=
    list_foldr_add_nonzero (by omega : 0 < d) (by simp) (hall T₀ (by simp)).1
  refine ⟨hne, ?_⟩
  cases P with
  | none =>
    have h0 : 0 ≤ B := by
      have := (hall T₀ (by simp)).2
      simpa [Price.eval] using this
    simp [Price.eval, Price.scale, h0]
  | some H =>
    have hD : 0 < H.scale := H.scale_pos
    have hexp := list_foldr_add_exp_sum H (T₀ :: rest) (by simp) (fun T hT => (hall T hT).1)
    have hle : ((T₀ :: rest).map (fun T => Real.exp (Price.eval (some H) T / H.scale))).sum ≤
        ((T₀ :: rest).length : ℝ) * Real.exp (B / H.scale) := by
      have hterm : ∀ x ∈ (T₀ :: rest).map (fun T => Real.exp (Price.eval (some H) T / H.scale)),
          x ≤ Real.exp (B / H.scale) := by
        intro x hx
        rcases List.mem_map.mp hx with ⟨T, hT, rfl⟩
        exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (hall T hT).2 (le_of_lt hD))
      calc ((T₀ :: rest).map (fun T => Real.exp (Price.eval (some H) T / H.scale))).sum
          ≤ (((T₀ :: rest).map (fun T => Real.exp (Price.eval (some H) T / H.scale))).length : ℝ) *
              Real.exp (B / H.scale) := by
            have := List.sum_le_card_nsmul _ (Real.exp (B / H.scale)) hterm
            simpa [nsmul_eq_mul] using this
        _ = ((T₀ :: rest).length : ℝ) * Real.exp (B / H.scale) := by simp
    have hpos_len : (0 : ℝ) < ((T₀ :: rest).length : ℝ) := by
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one]; positivity
    have hlog := Real.log_le_log (Real.exp_pos _) (hexp.symm ▸ hle)
    rw [Real.log_exp, Real.log_mul (ne_of_gt hpos_len) (ne_of_gt (Real.exp_pos _)),
      Real.log_exp] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt hD)
    rw [mul_div_cancel₀ _ (ne_of_gt hD), mul_add, mul_div_cancel₀ _ (ne_of_gt hD)] at hmul
    simpa [Price.scale, add_comm] using hmul

/-- Coordinate representation of `edgeObj K d i j q` when `i ≠ j`. -/
private noncomputable def edgeObj_equiv_piTensorObj (K : Type) [Field K] {d : ℕ}
    {i j : Fin d} (hij : i ≠ j) (q : ℕ) :
    let dims : Fin d → ℕ := fun s => if s = i ∨ s = j then q else 1
    TensorLinEquiv (edgeObj K d i j q)
      (piTensorObj K (fun s => Fin (dims s))
        (fun idx => if (idx i).1 = (idx j).1 then 1 else 0)) := by
  intro dims
  have hEq : edgeObj K d i j q =
      piTensorObj K (fun s => Fin (dims s))
        (fun idx => if (idx i).1 = (idx j).1 then 1 else 0) := by
    unfold edgeObj
    rw [dif_neg hij]
    change mkFinObj K dims _ = mkFinObj K dims _
    congr 1
    by_cases hq : q = 0
    · subst hq
      have hempty : IsEmpty (∀ s : Fin d, Fin (dims s)) :=
        ⟨fun idx => Fin.elim0 (by simpa [dims] using idx i)⟩
      simp
    · let mkIdx : Fin q → (∀ s : Fin d, Fin (dims s)) := fun a s =>
        if hs : s = i ∨ s = j then ⟨a.1, by simp only [dims, if_pos hs]; exact a.2⟩
        else ⟨0, by simp only [dims, if_neg hs]; omega⟩
      have hinj : Function.Injective mkIdx := by
        intro a b hab
        have hval := congrArg Fin.val (congrFun hab i)
        simp only [mkIdx, dif_pos (Or.inl rfl)] at hval
        exact Fin.ext hval
      have hsum_img :
          (∑ idx : ∀ s : Fin d, Fin (dims s),
            (if (idx i).1 = (idx j).1 then (1 : K) else 0) •
              tprod K (s := fun s => Fin (dims s) → K) (fun s => Pi.single (idx s) (1 : K))) =
          ∑ idx ∈ Finset.univ.image mkIdx,
            tprod K (s := fun s => Fin (dims s) → K) (fun s => Pi.single (idx s) (1 : K)) := by
        have hstep : (∑ idx : ∀ s : Fin d, Fin (dims s),
            (if (idx i).1 = (idx j).1 then (1 : K) else 0) •
              tprod K (s := fun s => Fin (dims s) → K) (fun s => Pi.single (idx s) (1 : K))) =
            ∑ idx : ∀ s : Fin d, Fin (dims s),
              if (idx i).1 = (idx j).1 then
                tprod K (s := fun s => Fin (dims s) → K) (fun s => Pi.single (idx s) (1 : K))
              else 0 := by
          refine Finset.sum_congr rfl fun idx _ => ?_
          split_ifs <;> simp
        rw [hstep, ← Finset.sum_filter]
        congr 1
        ext idx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hval
          have hi_lt : (idx i).1 < q := by simpa [dims] using (idx i).2
          refine ⟨⟨(idx i).1, hi_lt⟩, ?_⟩
          funext s
          dsimp only [mkIdx]
          by_cases hs : s = i ∨ s = j
          · rw [dif_pos hs]
            rcases hs with rfl | rfl
            · exact Fin.ext rfl
            · exact Fin.ext hval
          · rw [dif_neg hs]
            have hdim : dims s = 1 := if_neg hs
            have hlt1 : (idx s).1 < 1 := hdim ▸ (idx s).2
            exact Fin.ext (by omega)
        · rintro ⟨a, rfl⟩
          simp [mkIdx]
      have hsingle_eq : ∀ (idx : ∀ s : Fin d, Fin (dims s)),
          tprod K (s := fun s => Fin (dims s) → K)
            (fun s => @Pi.single (Fin (dims s)) (fun _ => K) _ (Classical.decEq _) (idx s) 1) =
          tprod K (s := fun s => Fin (dims s) → K) (fun s => Pi.single (idx s) 1) := by
        intro idx; congr 1; funext s; ext b; simp [Pi.single_apply]
      symm
      calc (piTensorObj K (fun s => Fin (dims s))
              (fun idx => if (idx i).1 = (idx j).1 then 1 else 0)).t
          = ∑ idx : ∀ s : Fin d, Fin (dims s),
              (if (idx i).1 = (idx j).1 then (1 : K) else 0) •
                tprod K (s := fun s => Fin (dims s) → K) (fun s => Pi.single (idx s) (1 : K)) := by
            simp only [piTensorObj]
            refine Finset.sum_congr rfl fun idx _ => ?_
            congr 1; exact hsingle_eq idx
        _ = ∑ idx ∈ Finset.univ.image mkIdx,
              tprod K (s := fun s => Fin (dims s) → K) (fun s => Pi.single (idx s) (1 : K)) :=
            hsum_img
        _ = ∑ a : Fin q,
              tprod K (s := fun s => Fin (dims s) → K) (fun s => Pi.single (mkIdx a s) (1 : K)) :=
            Finset.sum_image (fun a _ b _ h => hinj h)
        _ = ∑ a : Fin q, tprod K (s := finSpace K dims) fun s =>
              if hs : s = i ∨ s = j then
                Pi.single (⟨a.1, by simp only [dims, if_pos hs]; exact a.2⟩ : Fin (dims s)) (1 : K)
              else
                Pi.single (⟨0, by simp only [dims, if_neg hs]; omega⟩ : Fin (dims s)) (1 : K) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            congr 1; funext s; dsimp only [mkIdx]
            by_cases hs : s = i ∨ s = j <;> simp [hs]
  rw [hEq]
  exact TensorLinEquiv.refl _

private noncomputable def diagObj_equiv_piTensorObj (K : Type) [Field K] {d : ℕ} (hd : 0 < d)
    (q : ℕ) :
    TensorLinEquiv (MME.TensorObj.diagObj K d q)
      (piTensorObj K (fun _ => Fin q)
        (fun idx => if ∀ s : Fin d, idx s = idx ⟨0, hd⟩ then 1 else 0)) := by
  have hEq : MME.TensorObj.diagObj K d q =
      piTensorObj K (fun _ => Fin q)
        (fun idx => if ∀ s : Fin d, idx s = idx ⟨0, hd⟩ then 1 else 0) := by
    unfold MME.TensorObj.diagObj piTensorObj
    congr 1
    let mkConst : Fin q → (Fin d → Fin q) := fun a _ => a
    have hinj : Function.Injective mkConst := fun a b h => congrFun h ⟨0, hd⟩
    have hfilt : Finset.univ.filter (fun idx : Fin d → Fin q => ∀ s, idx s = idx ⟨0, hd⟩) =
        Finset.univ.image mkConst := by
      ext idx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hall; exact ⟨idx ⟨0, hd⟩, funext fun s => (hall s).symm⟩
      · rintro ⟨a, rfl⟩ s; rfl
    symm
    calc (∑ idx : Fin d → Fin q,
            (if ∀ s : Fin d, idx s = idx ⟨0, hd⟩ then (1 : K) else 0) •
              tprod K (s := fun _ : Fin d => Fin q → K)
                (fun s => @Pi.single (Fin q) (fun _ => K) _ (Classical.decEq _) (idx s) 1))
        = ∑ idx : Fin d → Fin q,
            if ∀ s : Fin d, idx s = idx ⟨0, hd⟩ then
              tprod K (s := fun _ : Fin d => Fin q → K) (fun s => Pi.single (idx s) (1 : K))
            else 0 := by
          refine Finset.sum_congr rfl fun idx _ => ?_
          split_ifs
          · rw [one_smul]; congr 1; funext s; ext b; simp [Pi.single_apply]
          · simp
      _ = ∑ idx ∈ Finset.univ.image mkConst,
            tprod K (s := fun _ : Fin d => Fin q → K) (fun s => Pi.single (idx s) (1 : K)) := by
          rw [← Finset.sum_filter, hfilt]
      _ = ∑ a : Fin q, tprod K (s := fun _ : Fin d => Fin q → K) (fun _ => Pi.single a (1 : K)) :=
          Finset.sum_image (fun a _ b _ h => hinj h)
  rw [hEq]
  exact TensorLinEquiv.refl _

private lemma price_eval_oneObj {K : Type} [Field K] {d : ℕ} {hd : 1 < d} (P : Price K d hd) :
    (MME.TensorObj.oneObj (K := K) (d := d)).t ≠ 0 ∧ P.eval MME.TensorObj.oneObj = 0 := by
  have h1 := oneObj_equiv_piTensorObj K (d := d)
  have h2 := diagObj_equiv_piTensorObj K (by omega : 0 < d) 1
  have h3 := piTensorObj_reindex (K := K) (fun _ : Fin d => PUnit) (fun _ : Fin d => Fin 1)
    (fun _ => { toFun := fun _ => 0, invFun := fun _ => PUnit.unit,
                left_inv := fun _ => rfl, right_inv := fun x => Subsingleton.elim _ _ })
    (fun _ => 1)
  have hcoef : (fun _ : Fin d → Fin 1 => (1 : K)) =
      (fun idx : Fin d → Fin 1 => if ∀ s : Fin d, idx s = idx ⟨0, by omega⟩ then 1 else 0) := by
    funext idx
    rw [if_pos (fun s => Subsingleton.elim _ _)]
  have heq : TensorLinEquiv (MME.TensorObj.oneObj (K := K) (d := d)) (MME.TensorObj.diagObj K d 1) :=
    (h1.trans (hcoef ▸ h3)).trans h2.symm
  have hne : (MME.TensorObj.oneObj (K := K) (d := d)).t ≠ 0 := by
    rw [h1.nonzero_iff, piTensorObj_t_ne_zero_iff]
    exact ⟨fun _ => PUnit.unit, one_ne_zero⟩
  refine ⟨hne, ?_⟩
  rw [(price_eval_congr_iso P heq.toIsomorphic hne).2, price_eval_diag P Nat.one_pos]
  simp

private lemma kron_ne_zero {K : Type} [Field K] {d : ℕ} {X Y : MME.TensorObj K d}
    (hX : X.t ≠ 0) (hY : Y.t ≠ 0) : (MME.TensorObj.kron X Y).t ≠ 0 := by
  let _ := X.acg; let _ := X.mod; let _ := X.fin
  let _ := Y.acg; let _ := Y.mod; let _ := Y.fin
  let bX := fun s => Module.Free.chooseBasis K (X.V s)
  let bY := fun s => Module.Free.chooseBasis K (Y.V s)
  let eX : ∀ s, X.V s ≃ₗ[K] (Module.Free.ChooseBasisIndex K (X.V s) → K) :=
    fun s => (bX s).equivFun
  let eY : ∀ s, Y.V s ≃ₗ[K] (Module.Free.ChooseBasisIndex K (Y.V s) → K) :=
    fun s => (bY s).equivFun
  let bPX := Basis.piTensorProduct bX
  let bPY := Basis.piTensorProduct bY
  let cX := fun idx => bPX.repr X.t idx
  let cY := fun idx => bPY.repr Y.t idx
  have hXeq : TensorLinEquiv X (piTensorObj K (fun s => Module.Free.ChooseBasisIndex K (X.V s)) cX) :=
    { equiv := eX
      map_t := by
        conv_lhs => rw [← bPX.sum_repr X.t]
        simp only [map_sum, map_smul, bPX, Basis.piTensorProduct_apply, PiTensorProduct.map_tprod]
        refine Finset.sum_congr rfl fun idx _ => ?_
        congr 1; congr 1; funext s; ext a
        simp only [LinearEquiv.coe_coe, eX, Pi.single_apply, Module.Basis.equivFun_self]
        by_cases h : idx s = a
        · rw [if_pos h, if_pos h.symm]
        · rw [if_neg h, if_neg (Ne.symm h)] }
  have hYeq : TensorLinEquiv Y (piTensorObj K (fun s => Module.Free.ChooseBasisIndex K (Y.V s)) cY) :=
    { equiv := eY
      map_t := by
        conv_lhs => rw [← bPY.sum_repr Y.t]
        simp only [map_sum, map_smul, bPY, Basis.piTensorProduct_apply, PiTensorProduct.map_tprod]
        refine Finset.sum_congr rfl fun idx _ => ?_
        congr 1; congr 1; funext s; ext a
        simp only [LinearEquiv.coe_coe, eY, Pi.single_apply, Module.Basis.equivFun_self]
        by_cases h : idx s = a
        · rw [if_pos h, if_pos h.symm]
        · rw [if_neg h, if_neg (Ne.symm h)] }
  obtain ⟨idxX, hidxX⟩ := (piTensorObj_t_ne_zero_iff _ _).mp (hXeq.nonzero_iff.mp hX)
  obtain ⟨idxY, hidxY⟩ := (piTensorObj_t_ne_zero_iff _ _).mp (hYeq.nonzero_iff.mp hY)
  have hkeq := (hXeq.kron hYeq).trans (kron_piTensorObj_equiv _ _ cX cY)
  rw [hkeq.nonzero_iff, piTensorObj_t_ne_zero_iff]
  exact ⟨fun s => (idxX s, idxY s), mul_ne_zero hidxX hidxY⟩

private lemma list_foldr_kron_eval {K : Type} [Field K] {d : ℕ} {hd : 1 < d} (P : Price K d hd)
    (l : List (MME.TensorObj K d)) (hl : ∀ T ∈ l, T.t ≠ 0) :
    (l.foldr MME.TensorObj.kron MME.TensorObj.oneObj).t ≠ 0 ∧
      P.eval (l.foldr MME.TensorObj.kron MME.TensorObj.oneObj) = (l.map P.eval).sum := by
  induction l with
  | nil =>
    exact ⟨(price_eval_oneObj P).1, (price_eval_oneObj P).2⟩
  | cons a rest ih =>
    have ha : a.t ≠ 0 := hl a (by simp)
    have ⟨hrest_ne, hrest_eval⟩ := ih (fun T hT => hl T (List.mem_cons_of_mem a hT))
    refine ⟨kron_ne_zero ha hrest_ne, ?_⟩
    simp only [List.foldr_cons, List.map_cons, List.sum_cons]
    rw [price_eval_kron P ha hrest_ne, hrest_eval]

/-- Every price's scale is bounded by the sum of distances from site `0`. -/
private lemma price_scale_le_sum_dist {K : Type} [Field K] {d : ℕ} {hd : 1 < d}
    (P : Price K d hd) :
    P.scale ≤ ∑ j ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin d), P.dist ⟨0, by omega⟩ j := by
  let s0 : Fin d := ⟨0, by omega⟩
  let edges : List (Fin d) := (Finset.univ.erase s0).toList
  have hmem_iff : ∀ s : Fin d, s ∈ edges ↔ s ≠ s0 := by
    intro s; simp [edges]
  let dims (r : Fin edges.length) (s : Fin d) : ℕ :=
    if s = s0 ∨ s = edges[r.1] then 2 else 1
  let E_list : List (MME.TensorObj K d) := edges.map (fun j => edgeObj K d s0 j 2)
  have hE_iso : TensorLinEquiv (E_list.foldr MME.TensorObj.kron MME.TensorObj.oneObj)
      (piTensorObj K (fun s => ∀ r : Fin edges.length, Fin (dims r s))
        (fun idx => ∏ r : Fin edges.length, if (idx s0 r).1 = (idx (edges[r.1]) r).1 then 1 else 0)) := by
    have h1 : ∀ (l : List (Fin d)) (_ : ∀ j ∈ l, s0 ≠ j),
        TensorLinEquiv
          ((l.map (fun j => edgeObj K d s0 j 2)).foldr MME.TensorObj.kron MME.TensorObj.oneObj)
          (l.foldr (fun j acc =>
            MME.TensorObj.kron
              (piTensorObj K (fun s => Fin (if s = s0 ∨ s = j then 2 else 1))
                (fun idx => if (idx s0).1 = (idx j).1 then 1 else 0)) acc)
            MME.TensorObj.oneObj) := by
      intro l
      induction l with
      | nil => intro _; exact TensorLinEquiv.refl _
      | cons a rest ih =>
        intro hl
        exact (edgeObj_equiv_piTensorObj K (hl a (by simp)) 2).kron
          (ih (fun j hj => hl j (List.mem_cons_of_mem a hj)))
    exact (h1 edges (fun j hj => ((hmem_iff j).mp hj).symm)).trans
      (list_foldr_kron_piTensorObj_equiv
        (fun j s => Fin (if s = s0 ∨ s = j then 2 else 1))
        (fun j idx => if (idx s0).1 = (idx j).1 then (1 : K) else 0) edges)
  have hdiag_iso := diagObj_equiv_piTensorObj K (by omega : 0 < d) 2
  have hpos_r : ∀ s : Fin d, s ≠ s0 → ∃ r : Fin edges.length, edges[r.1] = s := by
    intro s hs
    obtain ⟨r, hr⟩ := List.mem_iff_get.mp ((hmem_iff s).mpr hs)
    exact ⟨r, by simpa using hr⟩
  let M : ∀ s : Fin d, (∀ r : Fin edges.length, Fin (dims r s)) → Fin 2 → K :=
    fun s v a =>
      if hs : s = s0 then
        if ∀ r : Fin edges.length, (v r).1 = a.1 then 1 else 0
      else
        let r_s := Classical.choose (hpos_r s hs)
        if (v r_s).1 = a.1 then 1 else 0
  have hrest_pi : MME.TensorObj.Restrict
      (piTensorObj K (fun _ => Fin 2)
        (fun idx => if ∀ s : Fin d, idx s = idx s0 then 1 else 0))
      (piTensorObj K (fun s => ∀ r : Fin edges.length, Fin (dims r s))
        (fun idx => ∏ r : Fin edges.length,
          if (idx s0 r).1 = (idx (edges[r.1]) r).1 then 1 else 0)) := by
    apply piTensorObj_restrict_of_matrices _ _ _ _ M
    intro idx_α
    by_cases hall : ∀ s : Fin d, idx_α s = idx_α s0
    · rw [if_pos hall]
      let idx₀ : ∀ s : Fin d, ∀ r : Fin edges.length, Fin (dims r s) :=
        fun s r =>
          if hs : s = s0 ∨ s = edges[r.1] then
            ⟨(idx_α s0).1, by simp only [dims, if_pos hs]; exact (idx_α s0).2⟩
          else
            ⟨0, by simp only [dims, if_neg hs]; omega⟩
      symm
      rw [Finset.sum_eq_single idx₀]
      · have hprod1 : (∏ r : Fin edges.length,
            if (idx₀ s0 r).1 = (idx₀ (edges[r.1]) r).1 then (1 : K) else 0) = 1 :=
          Finset.prod_eq_one fun r _ => by simp [idx₀]
        have hprod2 : (∏ s : Fin d, M s (idx₀ s) (idx_α s)) = 1 := by
          refine Finset.prod_eq_one fun s _ => ?_
          dsimp only [M]
          by_cases hs : s = s0
          · subst hs; simp [idx₀]
          · rw [dif_neg hs]
            have hr := Classical.choose_spec (hpos_r s hs)
            have hval : (idx₀ s (Classical.choose (hpos_r s hs))).1 = (idx_α s0).1 := by
              dsimp only [idx₀]
              rw [dif_pos (Or.inr hr.symm)]
            rw [hval, hall s]; simp
        rw [hprod1, hprod2, mul_one]
      · intro idx_β _ hne
        by_contra hnz
        have h1 : ∀ r : Fin edges.length, (idx_β s0 r).1 = (idx_β (edges[r.1]) r).1 := by
          intro r; by_contra hr
          apply hnz; rw [Finset.prod_eq_zero (Finset.mem_univ r) (by simp [hr]), zero_mul]
        have h2 : ∀ r : Fin edges.length, (idx_β s0 r).1 = (idx_α s0).1 := by
          by_contra hr
          apply hnz
          have hm0 : M s0 (idx_β s0) (idx_α s0) = 0 := by simp [M, hr]
          rw [Finset.prod_eq_zero (Finset.mem_univ s0) hm0, mul_zero]
        apply hne
        funext s r
        dsimp only [idx₀]
        by_cases hs : s = s0 ∨ s = edges[r.1]
        · rw [dif_pos hs]
          rcases hs with rfl | rfl
          · exact Fin.ext (h2 r)
          · exact Fin.ext ((h1 r).symm.trans (h2 r))
        · rw [dif_neg hs]
          have hdim : dims r s = 1 := if_neg hs
          have hlt1 : (idx_β s r).1 < 1 := hdim ▸ (idx_β s r).2
          exact Fin.ext (by omega)
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [if_neg hall]
      symm
      refine Finset.sum_eq_zero fun idx_β _ => ?_
      by_cases h1 : ∀ r : Fin edges.length, (idx_β s0 r).1 = (idx_β (edges[r.1]) r).1
      · by_cases h2 : ∀ r : Fin edges.length, (idx_β s0 r).1 = (idx_α s0).1
        · obtain ⟨s, hs_ne⟩ : ∃ s : Fin d, idx_α s ≠ idx_α s0 := by
            push Not at hall; exact hall
          have hss0 : s ≠ s0 := fun h => hs_ne (by rw [h])
          let r_s := Classical.choose (hpos_r s hss0)
          have hr_s : edges[r_s.1] = s := Classical.choose_spec (hpos_r s hss0)
          have hval : (idx_β s r_s).1 = (idx_α s0).1 := by
            rw [← hr_s, ← h1 r_s, h2 r_s]
          have hne_val : (idx_β s r_s).1 ≠ (idx_α s).1 := by
            rw [hval]; intro h; exact hs_ne (Fin.ext h.symm)
          have hMs : M s (idx_β s) (idx_α s) = 0 := by
            simp [M, hss0, r_s, hne_val]
          rw [Finset.prod_eq_zero (Finset.mem_univ s) hMs, mul_zero]
        · have hM0 : M s0 (idx_β s0) (idx_α s0) = 0 := by simp [M, h2]
          rw [Finset.prod_eq_zero (Finset.mem_univ s0) hM0, mul_zero]
      · push Not at h1
        obtain ⟨r, hr⟩ := h1
        rw [Finset.prod_eq_zero (Finset.mem_univ r) (by simp [hr]), zero_mul]
  have hrest : MME.TensorObj.Restrict (MME.TensorObj.diagObj K d 2)
      (E_list.foldr MME.TensorObj.kron MME.TensorObj.oneObj) :=
    MME.TensorObj.Restrict.trans hdiag_iso.toIsomorphic.1
      (MME.TensorObj.Restrict.trans hrest_pi hE_iso.toIsomorphic.2)
  have hdiag_ne : (MME.TensorObj.diagObj K d 2).t ≠ 0 := by
    rw [hdiag_iso.nonzero_iff, piTensorObj_t_ne_zero_iff]
    exact ⟨fun _ => 0, by simp⟩
  have hE_ne : ∀ T ∈ E_list, T.t ≠ 0 := by
    intro T hT
    rcases List.mem_map.mp hT with ⟨j, hj, rfl⟩
    have hjne : s0 ≠ j := ((hmem_iff j).mp hj).symm
    rw [(edgeObj_equiv_piTensorObj K hjne 2).nonzero_iff, piTensorObj_t_ne_zero_iff]
    exact ⟨fun s => ⟨0, by dsimp only; split_ifs <;> omega⟩, by simp⟩
  have hmono := price_eval_mono P hrest hdiag_ne
  rw [price_eval_diag P (by omega : 0 < 2)] at hmono
  rw [(list_foldr_kron_eval P E_list hE_ne).2] at hmono
  have hsum_eq : (E_list.map P.eval).sum =
      (∑ j ∈ Finset.univ.erase s0, P.dist s0 j) * Real.log (2 : ℝ) := by
    rw [Finset.sum_mul]
    have hmap : E_list.map P.eval = edges.map (fun j => P.dist s0 j * Real.log (2 : ℝ)) := by
      simp only [E_list, List.map_map]
      refine List.map_congr_left fun j _ => ?_
      exact price_eval_edge P s0 j (by omega : 0 < 2)
    rw [hmap]
    exact Finset.sum_map_toList (Finset.univ.erase s0)
      (fun j => P.dist s0 j * Real.log (2 : ℝ))
  rw [hsum_eq] at hmono
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  exact le_of_mul_le_mul_right hmono hlog2

/-- General `TensorLinEquiv` for `relabelObj K f` on any `piTensorObj`. -/
private noncomputable def relabelObj_piTensorObj_equiv {K : Type} [Field K] {d d' : ℕ}
    (f : Fin d → Fin d') (α : Fin d → Type) [∀ i, Fintype (α i)]
    (c : (∀ i : Fin d, α i) → K) :
    TensorLinEquiv (relabelObj K f (piTensorObj K α c))
      (piTensorObj K (fun j : Fin d' => ∀ i : { i : Fin d // f i = j }, α i.1)
        (fun idx => c (fun i => idx (f i) ⟨i, rfl⟩))) := by
  let bFiber (j : Fin d') :=
    Basis.piTensorProduct (fun i : { i : Fin d // f i = j } => Pi.basisFun K (α i.1))
  refine
    { equiv := fun j => (bFiber j).equivFun
      map_t := ?_ }
  change PiTensorProduct.map (fun j => (bFiber j).equivFun.toLinearMap)
    (PiTensorProduct.lift (relabelMultilinear K f (piTensorObj K α c))
      (piTensorObj K α c).t) = _
  simp only [map_sum, map_smul, PiTensorProduct.lift.tprod, relabelMultilinear,
    MultilinearMap.coe_mk, PiTensorProduct.map_tprod]
  let eIdx : (∀ i : Fin d, α i) ≃
      (∀ j : Fin d', ∀ i : { i : Fin d // f i = j }, α i.1) :=
    { toFun := fun idx _ i => idx i.1
      invFun := fun idx' i => idx' (f i) ⟨i, rfl⟩
      left_inv := fun _ => rfl
      right_inv := fun idx' => by
        funext j ⟨i, hi⟩
        subst hi; rfl }
  refine Fintype.sum_equiv eIdx _ _ fun idx => ?_
  congr 1
  congr 1; funext j; ext g
  have hbasis : tprod K (fun i : { i : Fin d // f i = j } =>
      (Pi.single (idx i.1) (1 : K) : α i.1 → K)) = bFiber j (eIdx idx j) := by
    simp only [bFiber, Basis.piTensorProduct_apply, Pi.basisFun_apply]
    rfl
  have hev : (bFiber j).equivFun (tprod K (fun i : { i : Fin d // f i = j } =>
      (Pi.single (idx i.1) (1 : K) : α i.1 → K))) g =
      if eIdx idx j = g then 1 else 0 := by
    rw [hbasis, Module.Basis.equivFun_self]
  rw [LinearEquiv.coe_coe, hev]
  simp only [Pi.single_apply]
  by_cases h : eIdx idx j = g
  · rw [if_pos h, if_pos h.symm]
  · rw [if_neg h, if_neg (Ne.symm h)]

/-- Universal shipping bound for `piTensorObj` in any spectral space `X`. -/
private lemma shipping_bound_piTensorObj {K : Type} [Field K] {k : ℕ} (hk : 1 < k)
    (X : SpectralSpace K) (x : Fin k → X.carrier) (o : X.carrier)
    (α : Fin k → Type) [∀ i, Fintype (α i)] (c : (∀ i : Fin k, α i) → K)
    (hne : (piTensorObj K α c).t ≠ 0) :
    (X.price hk x).eval (piTensorObj K α c) ≤
      ∑ i : Fin k, dist o (x i) * Real.log (Fintype.card (α i) : ℝ) := by
  obtain ⟨idx₀, _⟩ := (piTensorObj_t_ne_zero_iff α c).mp hne
  have hcard_pos : ∀ i : Fin k, 0 < Fintype.card (α i) := fun i =>
    Fintype.card_pos_iff.mpr ⟨idx₀ i⟩
  let xo : Fin (k + 1) → X.carrier := Fin.snoc x o
  have hxo_comp : xo ∘ Fin.castSucc = x := by funext i; simp [xo]
  have hrelabel := X.price_relabel hk (by omega : 1 < k + 1) Fin.castSucc xo
    (piTensorObj K α c) hne
  rw [hxo_comp] at hrelabel
  rw [hrelabel]
  let P_xo := X.price (by omega : 1 < k + 1) xo
  let α' : Fin (k + 1) → Type := fun s => ∀ i : { i : Fin k // Fin.castSucc i = s }, α i.1
  let c' : (∀ s : Fin (k + 1), α' s) → K := fun idx => c (fun i => idx (Fin.castSucc i) ⟨i, rfl⟩)
  have hrel_iso := relabelObj_piTensorObj_equiv (K := K) Fin.castSucc α c
  let edges_k : List (Fin k) := List.finRange k
  let E_list : List (MME.TensorObj K (k + 1)) :=
    edges_k.map (fun i => edgeObj K (k + 1) (Fin.castSucc i) (Fin.last k) (Fintype.card (α i)))
  let dims (i : Fin k) (s : Fin (k + 1)) : ℕ :=
    if s = Fin.castSucc i ∨ s = Fin.last k then Fintype.card (α i) else 1
  have hE_iso : TensorLinEquiv (E_list.foldr MME.TensorObj.kron MME.TensorObj.oneObj)
      (piTensorObj K
        (fun s => ∀ r : Fin edges_k.length, Fin (dims (edges_k[r.1]) s))
        (fun idx => ∏ r : Fin edges_k.length,
          if (idx (Fin.castSucc (edges_k[r.1])) r).1 = (idx (Fin.last k) r).1 then 1 else 0)) := by
    have h1 : ∀ l : List (Fin k),
        TensorLinEquiv
          ((l.map (fun i => edgeObj K (k + 1) (Fin.castSucc i) (Fin.last k)
            (Fintype.card (α i)))).foldr MME.TensorObj.kron MME.TensorObj.oneObj)
          (l.foldr (fun i acc =>
            MME.TensorObj.kron
              (piTensorObj K (fun s => Fin (dims i s))
                (fun idx => if (idx (Fin.castSucc i)).1 = (idx (Fin.last k)).1 then 1 else 0)) acc)
            MME.TensorObj.oneObj) := by
      intro l
      induction l with
      | nil => exact TensorLinEquiv.refl _
      | cons a rest ih =>
        exact (edgeObj_equiv_piTensorObj K (Fin.castSucc_ne_last a) (Fintype.card (α a))).kron ih
    exact (h1 edges_k).trans
      (list_foldr_kron_piTensorObj_equiv (fun i s => Fin (dims i s))
        (fun i idx => if (idx (Fin.castSucc i)).1 = (idx (Fin.last k)).1 then (1 : K) else 0)
        edges_k)
  have hlen : edges_k.length = k := List.length_finRange
  let e_r : Fin k ≃ Fin edges_k.length := finCongr hlen.symm
  have hget : ∀ i : Fin k, edges_k[(e_r i).1] = i := fun i => by
    simp [edges_k, e_r]
  have hdim_last : ∀ i : Fin k, dims (edges_k[(e_r i).1]) (Fin.last k) = Fintype.card (α i) :=
    fun i => by simp [dims, hget i]
  let M : ∀ s : Fin (k + 1),
      (∀ r : Fin edges_k.length, Fin (dims (edges_k[r.1]) s)) → α' s → K :=
    fun s v a =>
      if hs : s = Fin.last k then
        c (fun i : Fin k =>
          (Fintype.equivFin (α i)).symm
            ⟨(v (e_r i)).1, lt_of_lt_of_eq (v (e_r i)).2 (by rw [hs, hdim_last i])⟩)
      else
        let i : Fin k := ⟨s.1, by have := s.2; have : s.1 ≠ k := fun h => hs (Fin.ext h); omega⟩
        have his : Fin.castSucc i = s := Fin.ext rfl
        if (v (e_r i)).1 = (Fintype.equivFin (α i) (a ⟨i, his⟩)).1 then 1 else 0
  have hrest_pi : MME.TensorObj.Restrict (piTensorObj K α' c')
      (piTensorObj K
        (fun s => ∀ r : Fin edges_k.length, Fin (dims (edges_k[r.1]) s))
        (fun idx => ∏ r : Fin edges_k.length,
          if (idx (Fin.castSucc (edges_k[r.1])) r).1 = (idx (Fin.last k) r).1 then 1 else 0)) := by
    apply piTensorObj_restrict_of_matrices _ _ _ _ M
    intro idx_α
    let a_i (i : Fin k) : Fin (Fintype.card (α i)) :=
      Fintype.equivFin (α i) (idx_α (Fin.castSucc i) ⟨i, rfl⟩)
    let idx₀ : ∀ s : Fin (k + 1), ∀ r : Fin edges_k.length, Fin (dims (edges_k[r.1]) s) :=
      fun s r =>
        if hs : s = Fin.castSucc (edges_k[r.1]) ∨ s = Fin.last k then
          ⟨(a_i (edges_k[r.1])).1, by simp only [dims, if_pos hs]; exact (a_i _).2⟩
        else
          ⟨0, by simp only [dims, if_neg hs]; omega⟩
    symm
    rw [Finset.sum_eq_single idx₀]
    · have hprod1 : (∏ r : Fin edges_k.length,
          if (idx₀ (Fin.castSucc (edges_k[r.1])) r).1 = (idx₀ (Fin.last k) r).1
          then (1 : K) else 0) = 1 :=
        Finset.prod_eq_one fun r _ => by simp [idx₀]
      have hprod2 : (∏ s : Fin (k + 1), M s (idx₀ s) (idx_α s)) = c' idx_α := by
        rw [Fin.prod_univ_castSucc]
        have hcast_one : (∏ i : Fin k, M (Fin.castSucc i) (idx₀ (Fin.castSucc i))
            (idx_α (Fin.castSucc i))) = 1 :=
          Finset.prod_eq_one fun i _ => by
            dsimp only [M]
            rw [dif_neg (Fin.castSucc_ne_last i)]
            have hval : (idx₀ (Fin.castSucc i) (e_r i)).1 = (a_i i).1 := by
              dsimp only [idx₀]
              rw [dif_pos (Or.inl (by rw [hget i]))]
              exact congrArg (fun j => (a_i j).1) (hget i)
            change (if (idx₀ (Fin.castSucc i) (e_r i)).1 = (a_i i).1 then (1 : K) else 0) = 1
            rw [hval, if_pos rfl]
        rw [hcast_one, one_mul]
        dsimp only [M, c']
        rw [dif_pos rfl]
        congr 1; funext i
        have hval : (idx₀ (Fin.last k) (e_r i)).1 = (a_i i).1 := by
          dsimp only [idx₀]
          rw [dif_pos (Or.inr rfl)]
          exact congrArg (fun j => (a_i j).1) (hget i)
        have hfin : (⟨(idx₀ (Fin.last k) (e_r i)).1,
            lt_of_lt_of_eq (idx₀ (Fin.last k) (e_r i)).2 (hdim_last i)⟩ :
            Fin (Fintype.card (α i))) = a_i i := Fin.ext hval
        rw [hfin]
        simp [a_i]
      rw [hprod1, one_mul, hprod2]
    · intro idx_β _ hne_β
      by_contra hnz
      have h1 : ∀ r : Fin edges_k.length,
          (idx_β (Fin.castSucc (edges_k[r.1])) r).1 = (idx_β (Fin.last k) r).1 := by
        intro r; by_contra hr
        apply hnz; rw [Finset.prod_eq_zero (Finset.mem_univ r) (by simp [hr]), zero_mul]
      have h2 : ∀ i : Fin k, (idx_β (Fin.castSucc i) (e_r i)).1 = (a_i i).1 := by
        intro i; by_contra hi
        apply hnz
        have hMi : M (Fin.castSucc i) (idx_β (Fin.castSucc i)) (idx_α (Fin.castSucc i)) = 0 := by
          dsimp only [M]
          rw [dif_neg (Fin.castSucc_ne_last i)]
          exact if_neg hi
        rw [Finset.prod_eq_zero (Finset.mem_univ (Fin.castSucc i)) hMi, mul_zero]
      apply hne_β
      funext s r
      dsimp only [idx₀]
      have h2r : (idx_β (Fin.castSucc (edges_k[r.1])) r).1 = (a_i (edges_k[r.1])).1 := by
        have hr_eq : r = e_r (edges_k[r.1]) := by ext; simp [e_r, edges_k]
        have h2' := h2 (edges_k[r.1])
        have hsub : ∀ (r' : Fin edges_k.length) (h : r = r'),
            (idx_β (Fin.castSucc (edges_k[r.1])) r).1 =
              (idx_β (Fin.castSucc (edges_k[r.1])) r').1 := by
          intro r' h; subst h; rfl
        rw [hsub (e_r (edges_k[r.1])) hr_eq]
        exact h2'
      by_cases hs : s = Fin.castSucc (edges_k[r.1]) ∨ s = Fin.last k
      · rw [dif_pos hs]
        rcases hs with rfl | rfl
        · exact Fin.ext h2r
        · exact Fin.ext ((h1 r).symm.trans h2r)
      · rw [dif_neg hs]
        have hdim : dims (edges_k[r.1]) s = 1 := if_neg hs
        have hlt1 : (idx_β s r).1 < 1 := hdim ▸ (idx_β s r).2
        exact Fin.ext (by omega)
    · intro h; exact absurd (Finset.mem_univ _) h
  have hrest : MME.TensorObj.Restrict (relabelObj K Fin.castSucc (piTensorObj K α c))
      (E_list.foldr MME.TensorObj.kron MME.TensorObj.oneObj) :=
    MME.TensorObj.Restrict.trans hrel_iso.toIsomorphic.1
      (MME.TensorObj.Restrict.trans hrest_pi hE_iso.toIsomorphic.2)
  have hrel_ne : (relabelObj K Fin.castSucc (piTensorObj K α c)).t ≠ 0 := by
    rw [hrel_iso.nonzero_iff, piTensorObj_t_ne_zero_iff]
    obtain ⟨idx, hidx⟩ := (piTensorObj_t_ne_zero_iff α c).mp hne
    refine ⟨fun _ i => idx i.1, hidx⟩
  have hE_ne : ∀ T ∈ E_list, T.t ≠ 0 := by
    intro T hT
    rcases List.mem_map.mp hT with ⟨i, _, rfl⟩
    rw [(edgeObj_equiv_piTensorObj K (Fin.castSucc_ne_last i) (Fintype.card (α i))).nonzero_iff,
      piTensorObj_t_ne_zero_iff]
    refine ⟨fun s => ⟨0, by dsimp only; split_ifs; exact hcard_pos i; omega⟩, by simp⟩
  have hmono := price_eval_mono P_xo hrest hrel_ne
  rw [(list_foldr_kron_eval P_xo E_list hE_ne).2] at hmono
  have hsum_eq : (E_list.map P_xo.eval).sum =
      ∑ i : Fin k, dist o (x i) * Real.log (Fintype.card (α i) : ℝ) := by
    have hmap : E_list.map P_xo.eval =
        edges_k.map (fun i => dist o (x i) * Real.log (Fintype.card (α i) : ℝ)) := by
      simp only [E_list, List.map_map]
      refine List.map_congr_left fun i _ => ?_
      change P_xo.eval (edgeObj K (k + 1) (Fin.castSucc i) (Fin.last k) (Fintype.card (α i))) = _
      rw [price_eval_edge P_xo (Fin.castSucc i) (Fin.last k) (hcard_pos i)]
      have hdist := X.price_edge (by omega : 1 < k + 1) xo (Fin.castSucc i) (Fin.last k)
      change P_xo.dist (Fin.castSucc i) (Fin.last k) * _ = _
      rw [hdist]
      simp [xo, dist_comm]
    rw [hmap, ← Fin.sum_univ_def]
  rw [hsum_eq] at hmono
  exact hmono

/-- Pfaffian of an odd-length list is zero. -/
private lemma pfaffianList_eq_zero_of_odd_length {α R : Type} [CommRing R] (M : α → α → R) :
    ∀ (l : List α), l.length % 2 = 1 → pfaffianList M l = 0
  | [], h => by simp at h
  | [_], _ => by simp [pfaffianList]
  | a :: b :: rest, h => by
    simp only [pfaffianList]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hj_len : ((b :: rest).eraseIdx j.1).length % 2 = 1 := by
      have hj := j.2
      rw [List.length_eraseIdx_of_lt hj]
      simp only [List.length_cons] at h hj ⊢
      omega
    rw [pfaffianList_eq_zero_of_odd_length M ((b :: rest).eraseIdx j.1) hj_len, mul_zero]
termination_by l => l.length
decreasing_by
  have hj := j.2
  simp only [List.length_eraseIdx, List.length_cons] at hj ⊢
  split_ifs; omega

private lemma cauchyVerts_length_mod_two {k : ℕ} {m : Fin k → ℕ}
    (I : ∀ s : Fin k, StrictPart (m s)) :
    (cauchyVerts I).length % 2 = (∑ s : Fin k, m s) % 2 := by
  have h1 : (cauchyVerts I).length = ∑ s : Fin k, (I s).1.card := by
    unfold cauchyVerts
    rw [List.length_flatMap]
    simp only [List.length_map, Finset.length_sort]
    rw [← Fin.sum_univ_def]
  rw [h1]
  have hcard_mod : ∀ S : Finset ℕ, S.card % 2 = (∑ i ∈ S, (2 * i + 1)) % 2 := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
      rw [Finset.card_insert_of_notMem ha, Finset.sum_insert ha]
      omega
  have hmod : ∀ s : Fin k, (I s).1.card % 2 = (m s) % 2 := fun s => by
    rw [hcard_mod (I s).1, (I s).2]
  have hsum_mod : ∀ (S : Finset (Fin k)),
      (∑ s ∈ S, (I s).1.card) % 2 = (∑ s ∈ S, m s) % 2 := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have := hmod a
      omega
  exact hsum_mod Finset.univ

private lemma cauchy_zero_of_odd_sum {K : Type} [Field K] {k : ℕ} (z : Fin k → K)
    (m : Fin k → ℕ) (hodd : (∑ s : Fin k, m s) % 2 = 1) :
    (cauchyTensorObj K z m).t = 0 := by
  by_contra hne
  have hne' := (cauchyTensorObj_equiv_piTensorObj z m).nonzero_iff.mp hne
  obtain ⟨I, hI⟩ := (piTensorObj_t_ne_zero_iff _ _).mp hne'
  exact hI (pfaffianList_eq_zero_of_odd_length _ _ (by rw [cauchyVerts_length_mod_two I, hodd]))

private lemma cauchy_zero_nonzero_and_price {K : Type} [Field K] {k : ℕ} {hk : 1 < k}
    (P : Price K k hk) (z : Fin k → K) :
    (cauchyTensorObj K z (fun _ => 0)).t ≠ 0 ∧
      P.eval (cauchyTensorObj K z (fun _ => 0)) = 0 := by
  have huniq : ∀ I : StrictPart 0, I = ⟨∅, by simp⟩ := by
    intro ⟨S, hS⟩
    apply Subtype.ext
    by_contra hne
    obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    have hle : 2 * a + 1 ≤ ∑ j ∈ S, (2 * j + 1) :=
      Finset.single_le_sum (f := fun j => 2 * j + 1) (fun _ _ => Nat.zero_le _) ha
    omega
  let e0 : StrictPart 0 ≃ PUnit :=
    { toFun := fun _ => PUnit.unit
      invFun := fun _ => ⟨∅, by simp⟩
      left_inv := fun I => (huniq I).symm
      right_inv := fun _ => rfl }
  have hpf : ∀ I : ∀ _ : Fin k, StrictPart 0,
      pfaffianList (cauchyPairEntry z) (cauchyVerts I) = 1 := by
    intro I
    have hverts : cauchyVerts I = [] := by
      unfold cauchyVerts
      rw [List.flatMap_eq_nil_iff]
      intro s _
      rw [huniq (I s)]
      simp
    rw [hverts]; simp [pfaffianList]
  have h1 : TensorLinEquiv (cauchyTensorObj K z (fun _ => 0))
      (piTensorObj K (fun _ => PUnit) (fun _ => 1)) := by
    have hcoef : (fun idx : ∀ _ : Fin k, PUnit =>
        pfaffianList (cauchyPairEntry z) (cauchyVerts (fun s => e0.symm (idx s)))) =
        fun _ => (1 : K) := funext fun idx => hpf _
    exact (cauchyTensorObj_equiv_piTensorObj z (fun _ => 0)).trans <|
      hcoef ▸ piTensorObj_reindex (fun _ => StrictPart 0) (fun _ => PUnit) (fun _ => e0)
        (fun I => pfaffianList (cauchyPairEntry z) (cauchyVerts I))
  have heq : TensorLinEquiv (cauchyTensorObj K z (fun _ => 0)) MME.TensorObj.oneObj :=
    h1.trans (oneObj_equiv_piTensorObj K).symm
  have ⟨hone_ne, hone_eval⟩ := price_eval_oneObj P
  have hne : (cauchyTensorObj K z (fun _ => 0)).t ≠ 0 := heq.nonzero_iff.mpr hone_ne
  exact ⟨hne, (price_eval_congr_iso P heq.toIsomorphic hne).2.trans hone_eval⟩

/-! ### Module 3: Exact rationality, properness, partial fractions, stars-and-bars, Lagrange -/

private def siteSum {k : ℕ} (l : List (Fin (k + 1) × ℕ)) (j : Fin k) : ℕ :=
  ((l.filter (fun v => decide (v.1 = Fin.castSucc j))).map (fun v => 2 * v.2 + 1)).sum

private def lastSum {k : ℕ} (l : List (Fin (k + 1) × ℕ)) : ℕ :=
  ((l.filter (fun v => decide (v.1 = Fin.last k))).map (fun v => 2 * v.2 + 1)).sum

private noncomputable def Q_list {F : Type} [Field F] {k : ℕ} (z : Fin k → F)
    (l : List (Fin (k + 1) × ℕ)) : Polynomial F :=
  ∏ j : Fin k, (Polynomial.X - Polynomial.C (z j)) ^ ((siteSum l j + lastSum l) / 2)

private lemma Q_list_monic {F : Type} [Field F] {k : ℕ} (z : Fin k → F)
    (l : List (Fin (k + 1) × ℕ)) : (Q_list z l).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun j _ => (Polynomial.monic_X_sub_C (z j)).pow _

private lemma Q_list_natDegree {F : Type} [Field F] {k : ℕ} (z : Fin k → F)
    (l : List (Fin (k + 1) × ℕ)) :
    (Q_list z l).natDegree = ∑ j : Fin k, (siteSum l j + lastSum l) / 2 := by
  unfold Q_list
  rw [Polynomial.natDegree_prod_of_monic _ _ (fun j _ => (Polynomial.monic_X_sub_C (z j)).pow _)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]

private lemma Q_list_eval {F : Type} [Field F] {k : ℕ} (z : Fin k → F)
    (l : List (Fin (k + 1) × ℕ)) (s : F) :
    (Q_list z l).eval s = ∏ j : Fin k, (s - z j) ^ ((siteSum l j + lastSum l) / 2) := by
  simp [Q_list, Polynomial.eval_prod]

private lemma list_filter_map_sum_eraseIdx {α : Type} (p : α → Bool) (f : α → ℕ)
    (l : List α) (t : Fin l.length) :
    ((l.filter p).map f).sum =
      (if p (l.get t) then f (l.get t) else 0) + (((l.eraseIdx t.1).filter p).map f).sum := by
  have hsplit : l = l.take t.1 ++ l.get t :: l.drop (t.1 + 1) := by
    have := List.take_append_drop t.1 l
    have hdrop : l.drop t.1 = l.get t :: l.drop (t.1 + 1) := by
      exact List.drop_eq_getElem_cons t.2
    rw [← hdrop, this]
  have herase : l.eraseIdx t.1 = l.take t.1 ++ l.drop (t.1 + 1) :=
    List.eraseIdx_eq_take_drop_succ l t.1
  conv_lhs => rw [hsplit]
  rw [herase, List.filter_append, List.filter_cons, List.filter_append,
    List.map_append, List.map_append, List.sum_append, List.sum_append]
  cases hp : p (l.get t)
  · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
  · simp only [↓reduceIte, List.map_cons, List.sum_cons]
    omega

private lemma siteSum_cons_eraseIdx {k : ℕ} (u : Fin (k + 1) × ℕ)
    (tail : List (Fin (k + 1) × ℕ)) (t : Fin tail.length) (j : Fin k) :
    siteSum (u :: tail) j =
      (if u.1 = Fin.castSucc j then 2 * u.2 + 1 else 0) +
      (if (tail.get t).1 = Fin.castSucc j then 2 * (tail.get t).2 + 1 else 0) +
      siteSum (tail.eraseIdx t.1) j := by
  unfold siteSum
  rw [List.filter_cons]
  have htail := list_filter_map_sum_eraseIdx (fun v : Fin (k + 1) × ℕ => decide (v.1 = Fin.castSucc j))
    (fun v => 2 * v.2 + 1) tail t
  by_cases hu : u.1 = Fin.castSucc j <;> by_cases hw : (tail.get t).1 = Fin.castSucc j <;>
    simp [hu, htail] <;> omega

private lemma lastSum_cons_eraseIdx {k : ℕ} (u : Fin (k + 1) × ℕ)
    (tail : List (Fin (k + 1) × ℕ)) (t : Fin tail.length) :
    lastSum (u :: tail) =
      (if u.1 = Fin.last k then 2 * u.2 + 1 else 0) +
      (if (tail.get t).1 = Fin.last k then 2 * (tail.get t).2 + 1 else 0) +
      lastSum (tail.eraseIdx t.1) := by
  unfold lastSum
  rw [List.filter_cons]
  have htail := list_filter_map_sum_eraseIdx (fun v : Fin (k + 1) × ℕ => decide (v.1 = Fin.last k))
    (fun v => 2 * v.2 + 1) tail t
  by_cases hu : u.1 = Fin.last k <;> by_cases hw : (tail.get t).1 = Fin.last k <;>
    simp [hu, htail] <;> omega

private lemma natDegree_prod_X_sub_C_pow {F : Type} [Field F] {ι : Type}
    (S : Finset ι) (z : ι → F) (e : ι → ℕ) :
    (∏ j ∈ S, (Polynomial.X - Polynomial.C (z j)) ^ (e j)).natDegree = ∑ j ∈ S, e j := by
  rw [Polynomial.natDegree_prod_of_monic _ _ (fun j _ => (Polynomial.monic_X_sub_C (z j)).pow _)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]

/-- Exact rationality and strict properness (when `lastSum l > 0`) of `pfaffianList`
as a function of the last coordinate `s`. -/
private lemma pfaffianList_rational_clear {F : Type} [Field F] {k : ℕ} (z : Fin k → F) :
    ∀ (l : List (Fin (k + 1) × ℕ)),
      ∃ P : Polynomial F,
        (∀ s : F, (∀ j : Fin k, s ≠ z j) →
          P.eval s = (Q_list z l).eval s * pfaffianList (cauchyPairEntry (Fin.snoc z s)) l) ∧
        (P = 0 ∨ P.natDegree ≤ (Q_list z l).natDegree) ∧
        (0 < lastSum l → P = 0 ∨ P.natDegree < (Q_list z l).natDegree)
  | [] => by
    refine ⟨Q_list z [], ?_, Or.inr le_rfl, fun h => by simp [lastSum] at h⟩
    intro s _; simp [pfaffianList]
  | [a] => by
    refine ⟨0, ?_, Or.inl rfl, fun _ => Or.inl rfl⟩
    intro s _; simp [pfaffianList]
  | u :: b :: rest => by
    let tail := b :: rest
    have hIH : ∀ t : Fin tail.length,
        ∃ P_t : Polynomial F,
          (∀ s : F, (∀ j : Fin k, s ≠ z j) →
            P_t.eval s = (Q_list z (tail.eraseIdx t.1)).eval s *
              pfaffianList (cauchyPairEntry (Fin.snoc z s)) (tail.eraseIdx t.1)) ∧
          (P_t = 0 ∨ P_t.natDegree ≤ (Q_list z (tail.eraseIdx t.1)).natDegree) ∧
          (0 < lastSum (tail.eraseIdx t.1) →
            P_t = 0 ∨ P_t.natDegree < (Q_list z (tail.eraseIdx t.1)).natDegree) := by
      intro t
      exact pfaffianList_rational_clear z (tail.eraseIdx t.1)
    let P_rec (t : Fin tail.length) : Polynomial F := Classical.choose (hIH t)
    have hP_rec : ∀ t : Fin tail.length,
        (∀ s : F, (∀ j : Fin k, s ≠ z j) →
          (P_rec t).eval s = (Q_list z (tail.eraseIdx t.1)).eval s *
            pfaffianList (cauchyPairEntry (Fin.snoc z s)) (tail.eraseIdx t.1)) ∧
        (P_rec t = 0 ∨ (P_rec t).natDegree ≤ (Q_list z (tail.eraseIdx t.1)).natDegree) ∧
        (0 < lastSum (tail.eraseIdx t.1) →
          P_rec t = 0 ∨ (P_rec t).natDegree < (Q_list z (tail.eraseIdx t.1)).natDegree) :=
      fun t => Classical.choose_spec (hIH t)
    let d_l (j : Fin k) : ℕ := (siteSum (u :: tail) j + lastSum (u :: tail)) / 2
    let d_t (t : Fin tail.length) (j : Fin k) : ℕ :=
      (siteSum (tail.eraseIdx t.1) j + lastSum (tail.eraseIdx t.1)) / 2
    have hle_d : ∀ (t : Fin tail.length) (j : Fin k), d_t t j ≤ d_l j := by
      intro t j
      have hs := siteSum_cons_eraseIdx u tail t j
      have hl := lastSum_cons_eraseIdx u tail t
      dsimp only [d_t, d_l]
      omega
    have hterm : ∀ t : Fin tail.length,
        ∃ T_t : Polynomial F,
          (∀ s : F, (∀ j : Fin k, s ≠ z j) →
            T_t.eval s = (Q_list z (u :: tail)).eval s *
              ((-1 : F) ^ t.1 * cauchyPairEntry (Fin.snoc z s) u (tail.get t) *
                pfaffianList (cauchyPairEntry (Fin.snoc z s)) (tail.eraseIdx t.1))) ∧
          (T_t = 0 ∨ T_t.natDegree ≤ (Q_list z (u :: tail)).natDegree) ∧
          (0 < lastSum (u :: tail) → T_t = 0 ∨ T_t.natDegree < (Q_list z (u :: tail)).natDegree) := by
      intro t
      let w := tail.get t
      by_cases hu : u.1 = Fin.last k
      · by_cases hw : w.1 = Fin.last k
        · refine ⟨0, ?_, Or.inl rfl, fun _ => Or.inl rfl⟩
          intro s _
          have hzero : cauchyPairEntry (Fin.snoc z s) u (tail.get t) = 0 := by
            change cauchyPairEntry (Fin.snoc z s) u w = 0
            simp [cauchyPairEntry, hu, hw]
          rw [Polynomial.eval_zero, hzero]; ring
        · let j₀ : Fin k := ⟨w.1.1, by have := w.1.2; have : w.1.1 ≠ k := fun h => hw (Fin.ext h); omega⟩
          have hj₀ : Fin.castSucc j₀ = w.1 := Fin.ext rfl
          have hd_j₀ : d_l j₀ = d_t t j₀ + (u.2 + w.2 + 1) := by
            have hs := siteSum_cons_eraseIdx u tail t j₀
            have hl := lastSum_cons_eraseIdx u tail t
            change siteSum (u :: tail) j₀ =
              (if u.1 = Fin.castSucc j₀ then 2 * u.2 + 1 else 0) +
              (if w.1 = Fin.castSucc j₀ then 2 * w.2 + 1 else 0) +
              siteSum (tail.eraseIdx t.1) j₀ at hs
            change lastSum (u :: tail) =
              (if u.1 = Fin.last k then 2 * u.2 + 1 else 0) +
              (if w.1 = Fin.last k then 2 * w.2 + 1 else 0) +
              lastSum (tail.eraseIdx t.1) at hl
            have hne_u : u.1 ≠ Fin.castSucc j₀ := by rw [hu]; exact (Fin.castSucc_ne_last j₀).symm
            rw [if_neg hne_u, if_pos hj₀.symm] at hs
            rw [if_pos hu, if_neg hw] at hl
            dsimp only [d_l, d_t]
            omega
          let c_const : F := (-1 : F) ^ t.1 * (-1 : F) ^ u.2 * (Nat.choose (u.2 + w.2) u.2 : F)
          let factor : Polynomial F :=
            ∏ j ∈ Finset.univ.erase j₀, (Polynomial.X - Polynomial.C (z j)) ^ (d_l j - d_t t j)
          let T_t : Polynomial F := Polynomial.C c_const * factor * P_rec t
          have hT_deg : T_t = 0 ∨ T_t.natDegree < (Q_list z (u :: tail)).natDegree := by
            by_cases h0 : T_t = 0
            · exact Or.inl h0
            · right
              have hPne : P_rec t ≠ 0 := by
                intro hP0; apply h0; simp [T_t, hP0]
              have hPdeg : (P_rec t).natDegree ≤ (Q_list z (tail.eraseIdx t.1)).natDegree :=
                (hP_rec t).2.1.resolve_left hPne
              have hle1 : T_t.natDegree ≤ (Polynomial.C c_const * factor).natDegree + (P_rec t).natDegree :=
                Polynomial.natDegree_mul_le
              have hle2 : (Polynomial.C c_const * factor).natDegree ≤ factor.natDegree := by
                calc (Polynomial.C c_const * factor).natDegree
                    ≤ (Polynomial.C c_const).natDegree + factor.natDegree := Polynomial.natDegree_mul_le
                  _ = factor.natDegree := by simp
              have hfac_deg : factor.natDegree = ∑ j ∈ Finset.univ.erase j₀, (d_l j - d_t t j) :=
                natDegree_prod_X_sub_C_pow _ _ _
              have hsum_diff : (∑ j ∈ Finset.univ.erase j₀, (d_l j - d_t t j)) +
                  (∑ j : Fin k, d_t t j) + (u.2 + w.2 + 1) = ∑ j : Fin k, d_l j := by
                rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
                  ← Finset.add_sum_erase _ d_l (Finset.mem_univ j₀)]
                have hsum_er : (∑ j ∈ Finset.univ.erase j₀, (d_l j - d_t t j)) +
                    (∑ j ∈ Finset.univ.erase j₀, d_t t j) = ∑ j ∈ Finset.univ.erase j₀, d_l j := by
                  rw [← Finset.sum_add_distrib]
                  refine Finset.sum_congr rfl fun j _ => Nat.sub_add_cancel (hle_d t j)
                omega
              rw [Q_list_natDegree] at hPdeg ⊢
              change T_t.natDegree < ∑ j : Fin k, d_l j
              change (P_rec t).natDegree ≤ ∑ j : Fin k, d_t t j at hPdeg
              omega
          refine ⟨T_t, ?_, hT_deg.imp id le_of_lt, fun _ => hT_deg⟩
          intro s hs
          have hpair : cauchyPairEntry (Fin.snoc z s) u (tail.get t) =
              (-1 : F) ^ u.2 * (Nat.choose (u.2 + w.2) u.2 : F) * (s - z j₀)⁻¹ ^ (u.2 + w.2 + 1) := by
            change cauchyPairEntry (Fin.snoc z s) u w = _
            have hne_uw : u.1 ≠ w.1 := by rw [hu]; exact Ne.symm hw
            have hsnoc_u : (Fin.snoc z s : Fin (k + 1) → F) u.1 = s := by rw [hu, Fin.snoc_last]
            have hsnoc_w : (Fin.snoc z s : Fin (k + 1) → F) w.1 = z j₀ := by rw [← hj₀, Fin.snoc_castSucc]
            simp [cauchyPairEntry, hne_uw, cauchyKernel, hsnoc_u, hsnoc_w, hs j₀]
          have hQ_eq : (Q_list z (u :: tail)).eval s * (s - z j₀)⁻¹ ^ (u.2 + w.2 + 1) =
              factor.eval s * (Q_list z (tail.eraseIdx t.1)).eval s := by
            simp only [Q_list_eval, factor, Polynomial.eval_prod, Polynomial.eval_pow,
              Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
            change (∏ j : Fin k, (s - z j) ^ d_l j) * (s - z j₀)⁻¹ ^ (u.2 + w.2 + 1) =
              (∏ j ∈ Finset.univ.erase j₀, (s - z j) ^ (d_l j - d_t t j)) *
                (∏ j : Fin k, (s - z j) ^ d_t t j)
            rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j₀),
              ← Finset.mul_prod_erase _ (fun j => (s - z j) ^ d_t t j) (Finset.mem_univ j₀)]
            have hne_sz : s - z j₀ ≠ 0 := sub_ne_zero.mpr (hs j₀)
            have hj₀_cancel : (s - z j₀) ^ d_l j₀ * (s - z j₀)⁻¹ ^ (u.2 + w.2 + 1) =
                (s - z j₀) ^ d_t t j₀ := by
              rw [hd_j₀, pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ hne_sz, one_pow, mul_one]
            have her_mul : (∏ j ∈ Finset.univ.erase j₀, (s - z j) ^ (d_l j - d_t t j)) *
                (∏ j ∈ Finset.univ.erase j₀, (s - z j) ^ d_t t j) =
                ∏ j ∈ Finset.univ.erase j₀, (s - z j) ^ d_l j := by
              rw [← Finset.prod_mul_distrib]
              refine Finset.prod_congr rfl fun j _ => ?_
              rw [← pow_add, Nat.sub_add_cancel (hle_d t j)]
            calc ((s - z j₀) ^ d_l j₀ * ∏ x ∈ Finset.univ.erase j₀, (s - z x) ^ d_l x) *
                  (s - z j₀)⁻¹ ^ (u.2 + w.2 + 1)
                = ((s - z j₀) ^ d_l j₀ * (s - z j₀)⁻¹ ^ (u.2 + w.2 + 1)) *
                    ∏ x ∈ Finset.univ.erase j₀, (s - z x) ^ d_l x := by ring
              _ = (s - z j₀) ^ d_t t j₀ *
                    ((∏ j ∈ Finset.univ.erase j₀, (s - z j) ^ (d_l j - d_t t j)) *
                     (∏ j ∈ Finset.univ.erase j₀, (s - z j) ^ d_t t j)) := by
                  rw [hj₀_cancel, her_mul]
              _ = (∏ j ∈ Finset.univ.erase j₀, (s - z j) ^ (d_l j - d_t t j)) *
                    ((s - z j₀) ^ d_t t j₀ * ∏ x ∈ Finset.univ.erase j₀, (s - z x) ^ d_t t x) := by
                  ring
          dsimp only [T_t, c_const]
          rw [Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C, (hP_rec t).1 s hs, hpair]
          calc ((-1 : F) ^ t.1 * (-1 : F) ^ u.2 * (Nat.choose (u.2 + w.2) u.2 : F)) *
                factor.eval s * ((Q_list z (tail.eraseIdx t.1)).eval s *
                  pfaffianList (cauchyPairEntry (Fin.snoc z s)) (tail.eraseIdx t.1))
              = ((-1 : F) ^ t.1 * (-1 : F) ^ u.2 * (Nat.choose (u.2 + w.2) u.2 : F)) *
                (factor.eval s * (Q_list z (tail.eraseIdx t.1)).eval s) *
                pfaffianList (cauchyPairEntry (Fin.snoc z s)) (tail.eraseIdx t.1) := by ring
            _ = ((-1 : F) ^ t.1 * (-1 : F) ^ u.2 * (Nat.choose (u.2 + w.2) u.2 : F)) *
                ((Q_list z (u :: tail)).eval s * (s - z j₀)⁻¹ ^ (u.2 + w.2 + 1)) *
                pfaffianList (cauchyPairEntry (Fin.snoc z s)) (tail.eraseIdx t.1) := by rw [← hQ_eq]
            _ = _ := by ring
      · by_cases hw : w.1 = Fin.last k
        · let j₀ : Fin k := ⟨u.1.1, by have := u.1.2; have : u.1.1 ≠ k := fun h => hu (Fin.ext h); omega⟩
          have hj₀ : Fin.castSucc j₀ = u.1 := Fin.ext rfl
          have hd_j₀ : d_l j₀ = d_t t j₀ + (u.2 + w.2 + 1) := by
            have hs := siteSum_cons_eraseIdx u tail t j₀
            have hl := lastSum_cons_eraseIdx u tail t
            change siteSum (u :: tail) j₀ =
              (if u.1 = Fin.castSucc j₀ then 2 * u.2 + 1 else 0) +
              (if w.1 = Fin.castSucc j₀ then 2 * w.2 + 1 else 0) +
              siteSum (tail.eraseIdx t.1) j₀ at hs
            change lastSum (u :: tail) =
              (if u.1 = Fin.last k then 2 * u.2 + 1 else 0) +
              (if w.1 = Fin.last k then 2 * w.2 + 1 else 0) +
              lastSum (tail.eraseIdx t.1) at hl
            have hne_w : w.1 ≠ Fin.castSucc j₀ := by rw [hw]; exact (Fin.castSucc_ne_last j₀).symm
            rw [if_pos hj₀.symm, if_neg hne_w] at hs
            rw [if_neg hu, if_pos hw] at hl
            dsimp only [d_l, d_t]
            omega
          let c_const : F := (-1 : F) ^ t.1 * (-1 : F) ^ u.2 * (-1 : F) ^ (u.2 + w.2 + 1) *
            (Nat.choose (u.2 + w.2) u.2 : F)
          let factor : Polynomial F :=
            ∏ j ∈ Finset.univ.erase j₀, (Polynomial.X - Polynomial.C (z j)) ^ (d_l j - d_t t j)
          let T_t : Polynomial F := Polynomial.C c_const * factor * P_rec t
          have hT_deg : T_t = 0 ∨ T_t.natDegree < (Q_list z (u :: tail)).natDegree := by
            by_cases h0 : T_t = 0
            · exact Or.inl h0
            · right
              have hPne : P_rec t ≠ 0 := by intro hP0; apply h0; simp [T_t, hP0]
              have hPdeg : (P_rec t).natDegree ≤ (Q_list z (tail.eraseIdx t.1)).natDegree :=
                (hP_rec t).2.1.resolve_left hPne
              have hle1 : T_t.natDegree ≤ (Polynomial.C c_const * factor).natDegree + (P_rec t).natDegree :=
                Polynomial.natDegree_mul_le
              have hle2 : (Polynomial.C c_const * factor).natDegree ≤ factor.natDegree := by
                calc (Polynomial.C c_const * factor).natDegree
                    ≤ (Polynomial.C c_const).natDegree + factor.natDegree := Polynomial.natDegree_mul_le
                  _ = factor.natDegree := by simp
              have hfac_deg : factor.natDegree = ∑ j ∈ Finset.univ.erase j₀, (d_l j - d_t t j) :=
                natDegree_prod_X_sub_C_pow _ _ _
              have hsum_diff : (∑ j ∈ Finset.univ.erase j₀, (d_l j - d_t t j)) +
                  (∑ j : Fin k, d_t t j) + (u.2 + w.2 + 1) = ∑ j : Fin k, d_l j := by
                rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
                  ← Finset.add_sum_erase _ d_l (Finset.mem_univ j₀)]
                have hsum_er : (∑ j ∈ Finset.univ.erase j₀, (d_l j - d_t t j)) +
                    (∑ j ∈ Finset.univ.erase j₀, d_t t j) = ∑ j ∈ Finset.univ.erase j₀, d_l j := by
                  rw [← Finset.sum_add_distrib]
                  refine Finset.sum_congr rfl fun j _ => Nat.sub_add_cancel (hle_d t j)
                omega
              rw [Q_list_natDegree] at hPdeg ⊢
              change T_t.natDegree < ∑ j : Fin k, d_l j
              change (P_rec t).natDegree ≤ ∑ j : Fin k, d_t t j at hPdeg
              omega
          refine ⟨T_t, ?_, hT_deg.imp id le_of_lt, fun _ => hT_deg⟩
          intro s hs
          have hpair : cauchyPairEntry (Fin.snoc z s) u (tail.get t) =
              (-1 : F) ^ u.2 * (-1 : F) ^ (u.2 + w.2 + 1) * (Nat.choose (u.2 + w.2) u.2 : F) *
                (s - z j₀)⁻¹ ^ (u.2 + w.2 + 1) := by
            change cauchyPairEntry (Fin.snoc z s) u w = _
            have hne_uw : u.1 ≠ w.1 := by rw [hw]; exact hu
            have hsnoc_u : (Fin.snoc z s : Fin (k + 1) → F) u.1 = z j₀ := by rw [← hj₀, Fin.snoc_castSucc]
            have hsnoc_w : (Fin.snoc z s : Fin (k + 1) → F) w.1 = s := by rw [hw, Fin.snoc_last]
            have hneg : (z j₀ - s)⁻¹ = (-1 : F) * (s - z j₀)⁻¹ := by
              rw [show z j₀ - s = (-1 : F) * (s - z j₀) by ring, mul_inv, inv_neg, inv_one]
            simp only [cauchyPairEntry, hne_uw, ↓reduceIte, cauchyKernel, hsnoc_u, hsnoc_w,
              Ne.symm (hs j₀), hneg, mul_pow]
            ring
          have hQ_eq : (Q_list z (u :: tail)).eval s * (s - z j₀)⁻¹ ^ (u.2 + w.2 + 1) =
              factor.eval s * (Q_list z (tail.eraseIdx t.1)).eval s := by
            simp only [Q_list_eval, factor, Polynomial.eval_prod, Polynomial.eval_pow,
              Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
            change (∏ j : Fin k, (s - z j) ^ d_l j) * (s - z j₀)⁻¹ ^ (u.2 + w.2 + 1) =
              (∏ j ∈ Finset.univ.erase j₀, (s - z j) ^ (d_l j - d_t t j)) *
                (∏ j : Fin k, (s - z j) ^ d_t t j)
            rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j₀),
              ← Finset.mul_prod_erase _ (fun j => (s - z j) ^ d_t t j) (Finset.mem_univ j₀)]
            have hne_sz : s - z j₀ ≠ 0 := sub_ne_zero.mpr (hs j₀)
            have hj₀_cancel : (s - z j₀) ^ d_l j₀ * (s - z j₀)⁻¹ ^ (u.2 + w.2 + 1) =
                (s - z j₀) ^ d_t t j₀ := by
              rw [hd_j₀, pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ hne_sz, one_pow, mul_one]
            have her_mul : (∏ j ∈ Finset.univ.erase j₀, (s - z j) ^ (d_l j - d_t t j)) *
                (∏ j ∈ Finset.univ.erase j₀, (s - z j) ^ d_t t j) =
                ∏ j ∈ Finset.univ.erase j₀, (s - z j) ^ d_l j := by
              rw [← Finset.prod_mul_distrib]
              refine Finset.prod_congr rfl fun j _ => ?_
              rw [← pow_add, Nat.sub_add_cancel (hle_d t j)]
            calc ((s - z j₀) ^ d_l j₀ * ∏ x ∈ Finset.univ.erase j₀, (s - z x) ^ d_l x) *
                  (s - z j₀)⁻¹ ^ (u.2 + w.2 + 1)
                = ((s - z j₀) ^ d_l j₀ * (s - z j₀)⁻¹ ^ (u.2 + w.2 + 1)) *
                    ∏ x ∈ Finset.univ.erase j₀, (s - z x) ^ d_l x := by ring
              _ = (s - z j₀) ^ d_t t j₀ *
                    ((∏ j ∈ Finset.univ.erase j₀, (s - z j) ^ (d_l j - d_t t j)) *
                     (∏ j ∈ Finset.univ.erase j₀, (s - z j) ^ d_t t j)) := by
                  rw [hj₀_cancel, her_mul]
              _ = (∏ j ∈ Finset.univ.erase j₀, (s - z j) ^ (d_l j - d_t t j)) *
                    ((s - z j₀) ^ d_t t j₀ * ∏ x ∈ Finset.univ.erase j₀, (s - z x) ^ d_t t x) := by
                  ring
          dsimp only [T_t, c_const]
          rw [Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C, (hP_rec t).1 s hs, hpair]
          calc ((-1 : F) ^ t.1 * (-1 : F) ^ u.2 * (-1 : F) ^ (u.2 + w.2 + 1) *
                  (Nat.choose (u.2 + w.2) u.2 : F)) * factor.eval s *
                ((Q_list z (tail.eraseIdx t.1)).eval s *
                  pfaffianList (cauchyPairEntry (Fin.snoc z s)) (tail.eraseIdx t.1))
              = ((-1 : F) ^ t.1 * (-1 : F) ^ u.2 * (-1 : F) ^ (u.2 + w.2 + 1) *
                  (Nat.choose (u.2 + w.2) u.2 : F)) *
                (factor.eval s * (Q_list z (tail.eraseIdx t.1)).eval s) *
                pfaffianList (cauchyPairEntry (Fin.snoc z s)) (tail.eraseIdx t.1) := by ring
            _ = ((-1 : F) ^ t.1 * (-1 : F) ^ u.2 * (-1 : F) ^ (u.2 + w.2 + 1) *
                  (Nat.choose (u.2 + w.2) u.2 : F)) *
                ((Q_list z (u :: tail)).eval s * (s - z j₀)⁻¹ ^ (u.2 + w.2 + 1)) *
                pfaffianList (cauchyPairEntry (Fin.snoc z s)) (tail.eraseIdx t.1) := by rw [← hQ_eq]
            _ = _ := by ring
        · -- Both `u.1 ≠ last k` and `w.1 ≠ last k`: constant pairing entry
          let iu : Fin k := ⟨u.1.1, by have := u.1.2; have : u.1.1 ≠ k := fun h => hu (Fin.ext h); omega⟩
          let iw : Fin k := ⟨w.1.1, by have := w.1.2; have : w.1.1 ≠ k := fun h => hw (Fin.ext h); omega⟩
          have hiu : Fin.castSucc iu = u.1 := Fin.ext rfl
          have hiw : Fin.castSucc iw = w.1 := Fin.ext rfl
          let c_const : F := (-1 : F) ^ t.1 * cauchyPairEntry z (iu, u.2) (iw, w.2)
          let factor : Polynomial F :=
            ∏ j : Fin k, (Polynomial.X - Polynomial.C (z j)) ^ (d_l j - d_t t j)
          let T_t : Polynomial F := Polynomial.C c_const * factor * P_rec t
          have hlast_eq : lastSum (u :: tail) = lastSum (tail.eraseIdx t.1) := by
            have hl := lastSum_cons_eraseIdx u tail t
            change lastSum (u :: tail) =
              (if u.1 = Fin.last k then 2 * u.2 + 1 else 0) +
              (if w.1 = Fin.last k then 2 * w.2 + 1 else 0) +
              lastSum (tail.eraseIdx t.1) at hl
            rw [if_neg hu, if_neg hw] at hl
            omega
          have hfac_deg : factor.natDegree = ∑ j : Fin k, (d_l j - d_t t j) :=
            natDegree_prod_X_sub_C_pow _ _ _
          have hsum_add : (∑ j : Fin k, (d_l j - d_t t j)) + (∑ j : Fin k, d_t t j) =
              ∑ j : Fin k, d_l j := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ => Nat.sub_add_cancel (hle_d t j)
          refine ⟨T_t, ?_, ?_, ?_⟩
          · intro s hs
            have hpair : cauchyPairEntry (Fin.snoc z s) u (tail.get t) =
                cauchyPairEntry z (iu, u.2) (iw, w.2) := by
              change cauchyPairEntry (Fin.snoc z s) u w = _
              have hiff : u.1 = w.1 ↔ iu = iw := by
                rw [← hiu, ← hiw]; exact Fin.castSucc_inj
              have hsu : (Fin.snoc z s : Fin (k + 1) → F) u.1 = z iu := by rw [← hiu, Fin.snoc_castSucc]
              have hsw : (Fin.snoc z s : Fin (k + 1) → F) w.1 = z iw := by rw [← hiw, Fin.snoc_castSucc]
              simp only [cauchyPairEntry, hiff, hsu, hsw]
            have hQ_eq : (Q_list z (u :: tail)).eval s =
                factor.eval s * (Q_list z (tail.eraseIdx t.1)).eval s := by
              simp only [Q_list_eval, factor, Polynomial.eval_prod, Polynomial.eval_pow,
                Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
              rw [← Finset.prod_mul_distrib]
              refine Finset.prod_congr rfl fun j _ => ?_
              rw [← pow_add, Nat.sub_add_cancel (hle_d t j)]
            dsimp only [T_t, c_const]
            rw [Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C, (hP_rec t).1 s hs,
              hpair, hQ_eq]
            ring
          · by_cases h0 : T_t = 0
            · exact Or.inl h0
            · right
              have hPne : P_rec t ≠ 0 := by intro hP0; apply h0; simp [T_t, hP0]
              have hPdeg : (P_rec t).natDegree ≤ (Q_list z (tail.eraseIdx t.1)).natDegree :=
                (hP_rec t).2.1.resolve_left hPne
              have hle1 : T_t.natDegree ≤ (Polynomial.C c_const * factor).natDegree + (P_rec t).natDegree :=
                Polynomial.natDegree_mul_le
              have hle2 : (Polynomial.C c_const * factor).natDegree ≤ factor.natDegree := by
                calc (Polynomial.C c_const * factor).natDegree
                    ≤ (Polynomial.C c_const).natDegree + factor.natDegree := Polynomial.natDegree_mul_le
                  _ = factor.natDegree := by simp
              have hQd1 : (Q_list z (u :: tail)).natDegree = ∑ j : Fin k, d_l j := Q_list_natDegree _ _
              have hQd2 : (Q_list z (tail.eraseIdx t.1)).natDegree = ∑ j : Fin k, d_t t j := Q_list_natDegree _ _
              omega
          · intro hpos
            by_cases h0 : T_t = 0
            · exact Or.inl h0
            · right
              have hPne : P_rec t ≠ 0 := by intro hP0; apply h0; simp [T_t, hP0]
              have hPdeg : (P_rec t).natDegree < (Q_list z (tail.eraseIdx t.1)).natDegree :=
                ((hP_rec t).2.2 (hlast_eq ▸ hpos)).resolve_left hPne
              have hle1 : T_t.natDegree ≤ (Polynomial.C c_const * factor).natDegree + (P_rec t).natDegree :=
                Polynomial.natDegree_mul_le
              have hle2 : (Polynomial.C c_const * factor).natDegree ≤ factor.natDegree := by
                calc (Polynomial.C c_const * factor).natDegree
                    ≤ (Polynomial.C c_const).natDegree + factor.natDegree := Polynomial.natDegree_mul_le
                  _ = factor.natDegree := by simp
              have hQd1 : (Q_list z (u :: tail)).natDegree = ∑ j : Fin k, d_l j := Q_list_natDegree _ _
              have hQd2 : (Q_list z (tail.eraseIdx t.1)).natDegree = ∑ j : Fin k, d_t t j := Q_list_natDegree _ _
              omega
    let T (t : Fin tail.length) : Polynomial F := Classical.choose (hterm t)
    have hT : ∀ t : Fin tail.length,
        (∀ s : F, (∀ j : Fin k, s ≠ z j) →
          (T t).eval s = (Q_list z (u :: tail)).eval s *
            ((-1 : F) ^ t.1 * cauchyPairEntry (Fin.snoc z s) u (tail.get t) *
              pfaffianList (cauchyPairEntry (Fin.snoc z s)) (tail.eraseIdx t.1))) ∧
        (T t = 0 ∨ (T t).natDegree ≤ (Q_list z (u :: tail)).natDegree) ∧
        (0 < lastSum (u :: tail) → T t = 0 ∨ (T t).natDegree < (Q_list z (u :: tail)).natDegree) :=
      fun t => Classical.choose_spec (hterm t)
    refine ⟨∑ t : Fin tail.length, T t, ?_, ?_, ?_⟩
    · intro s hs
      rw [Polynomial.eval_finsetSum]
      simp only [pfaffianList, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => (hT t).1 s hs
    · by_cases h0 : (∑ t : Fin tail.length, T t) = 0
      · exact Or.inl h0
      · right
        refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun t _ => ?_
        rcases (hT t).2.1 with hTt0 | hTtdeg
        · rw [hTt0, Polynomial.natDegree_zero]; exact Nat.zero_le _
        · exact hTtdeg
    · intro hpos
      by_cases h0 : (∑ t : Fin tail.length, T t) = 0
      · exact Or.inl h0
      · right
        have hQpos : 0 < (Q_list z (u :: tail)).natDegree := by
          by_contra hQ0
          have hQzero : (Q_list z (u :: tail)).natDegree = 0 := by omega
          apply h0
          refine Finset.sum_eq_zero fun t _ => ?_
          rcases (hT t).2.2 hpos with hTt0 | hTtlt
          · exact hTt0
          · omega
        have hle := Polynomial.natDegree_sum_le_of_forall_le Finset.univ T
          (n := (Q_list z (u :: tail)).natDegree - 1) fun t _ => by
            rcases (hT t).2.2 hpos with hTt0 | hTtlt
            · rw [hTt0, Polynomial.natDegree_zero]; exact Nat.zero_le _
            · omega
        change (∑ t : Fin tail.length, T t).natDegree < (Q_list z (u :: tail)).natDegree
        omega
termination_by l => l.length
decreasing_by
  have ht := t.2
  simp only [List.length_eraseIdx, List.length_cons] at ht ⊢
  split_ifs <;> omega

private lemma siteSum_cauchyVerts {k : ℕ} {m : Fin (k + 1) → ℕ}
    (I : ∀ s : Fin (k + 1), StrictPart (m s)) (j : Fin k) :
    siteSum (cauchyVerts I) j = m (Fin.castSucc j) := by
  unfold siteSum cauchyVerts
  rw [List.filter_flatMap]
  have hblk : ∀ s : Fin (k + 1),
      ((((I s).1.sort (· ≤ ·)).map fun g => (s, g)).filter
        (fun v => decide (v.1 = Fin.castSucc j))) =
      if s = Fin.castSucc j then ((I s).1.sort (· ≤ ·)).map fun g => (s, g) else [] := by
    intro s
    by_cases hs : s = Fin.castSucc j
    · subst hs; rw [if_pos rfl, List.filter_eq_self.mpr]
      intro v hv; rcases List.mem_map.mp hv with ⟨g, _, rfl⟩; simp
    · rw [if_neg hs, List.filter_eq_nil_iff]
      intro v hv; rcases List.mem_map.mp hv with ⟨g, _, rfl⟩; simp [hs]
  simp_rw [hblk]
  have hsum : ∀ (l : List (Fin (k + 1))),
      ((l.flatMap fun s => if s = Fin.castSucc j then
          ((I s).1.sort (· ≤ ·)).map fun g => (s, g) else []).map
        fun v => 2 * v.2 + 1).sum =
      (l.map fun s => if s = Fin.castSucc j then m s else 0).sum := by
    intro l
    induction l with
    | nil => simp
    | cons a rest ih =>
      simp only [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons,
        List.sum_cons]
      congr 1
      by_cases ha : a = Fin.castSucc j
      · rw [if_pos ha, if_pos ha, List.map_map]
        have hcomp : ((fun v : Fin (k + 1) × ℕ => 2 * v.2 + 1) ∘ fun g => (a, g)) =
            fun g => 2 * g + 1 := rfl
        rw [hcomp]
        have := Finset.sum_map_toList (I a).1 (fun g => 2 * g + 1)
        have hperm : ((I a).1.sort (· ≤ ·)).Perm (I a).1.toList :=
          (Finset.sort_perm_toList (I a).1 (· ≤ ·))
        rw [(hperm.map (fun g => 2 * g + 1)).sum_eq, this, (I a).2]
      · simp [ha]
  rw [hsum, ← Fin.sum_univ_def]
  simp

private lemma lastSum_cauchyVerts {k : ℕ} {m : Fin (k + 1) → ℕ}
    (I : ∀ s : Fin (k + 1), StrictPart (m s)) :
    lastSum (cauchyVerts I) = m (Fin.last k) := by
  unfold lastSum cauchyVerts
  rw [List.filter_flatMap]
  have hblk : ∀ s : Fin (k + 1),
      ((((I s).1.sort (· ≤ ·)).map fun g => (s, g)).filter
        (fun v => decide (v.1 = Fin.last k))) =
      if s = Fin.last k then ((I s).1.sort (· ≤ ·)).map fun g => (s, g) else [] := by
    intro s
    by_cases hs : s = Fin.last k
    · subst hs; rw [if_pos rfl, List.filter_eq_self.mpr]
      intro v hv; rcases List.mem_map.mp hv with ⟨g, _, rfl⟩; simp
    · rw [if_neg hs, List.filter_eq_nil_iff]
      intro v hv; rcases List.mem_map.mp hv with ⟨g, _, rfl⟩; simp [hs]
  simp_rw [hblk]
  have hsum : ∀ (l : List (Fin (k + 1))),
      ((l.flatMap fun s => if s = Fin.last k then
          ((I s).1.sort (· ≤ ·)).map fun g => (s, g) else []).map
        fun v => 2 * v.2 + 1).sum =
      (l.map fun s => if s = Fin.last k then m s else 0).sum := by
    intro l
    induction l with
    | nil => simp
    | cons a rest ih =>
      simp only [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons,
        List.sum_cons]
      congr 1
      by_cases ha : a = Fin.last k
      · rw [if_pos ha, if_pos ha, List.map_map]
        have hcomp : ((fun v : Fin (k + 1) × ℕ => 2 * v.2 + 1) ∘ fun g => (a, g)) =
            fun g => 2 * g + 1 := rfl
        rw [hcomp]
        have := Finset.sum_map_toList (I a).1 (fun g => 2 * g + 1)
        have hperm := Finset.sort_perm_toList (I a).1 (· ≤ ·)
        rw [(hperm.map (fun g => 2 * g + 1)).sum_eq, this, (I a).2]
      · simp [ha]
  rw [hsum, ← Fin.sum_univ_def]
  simp

/-- Partial fraction expansion over any field `F` for a strictly proper rational function
`P / ∏ j, (X - z j)^{d j}` with distinct poles `z j`. -/
private lemma partial_fraction_eval {F : Type} [Field F] {k : ℕ} (z : Fin k → F)
    (hz : Function.Injective z) (d : Fin k → ℕ) (P : Polynomial F)
    (hdeg : P = 0 ∨ P.natDegree < (∏ j : Fin k, (Polynomial.X - Polynomial.C (z j)) ^ (d j)).natDegree)
    (a : Fin k → ℕ → F)
    (ha : ∀ (i : Fin k),
      let R_i : Polynomial F :=
        ∏ j ∈ Finset.univ.erase i, (Polynomial.C (z i - z j) + Polynomial.X) ^ (d j)
      ∀ m : ℕ, m < d i →
        (P.comp (Polynomial.C (z i) + Polynomial.X)).coeff m =
          PowerSeries.coeff m ((R_i : PowerSeries F) *
            PowerSeries.mk (fun t => if t < d i then a i t else 0))) :
    ∀ s : F, (∀ j : Fin k, s ≠ z j) →
      P.eval s / (∏ j : Fin k, (s - z j) ^ (d j)) =
        ∑ i : Fin k, ∑ t ∈ Finset.range (d i), a i t * (s - z i) ^ t / (s - z i) ^ (d i) := by
  let Q : Polynomial F := ∏ j : Fin k, (Polynomial.X - Polynomial.C (z j)) ^ (d j)
  change P = 0 ∨ P.natDegree < Q.natDegree at hdeg
  let Q_er (i : Fin k) : Polynomial F :=
    ∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (z j)) ^ (d j)
  let PP (i : Fin k) : Polynomial F :=
    ∑ t ∈ Finset.range (d i), Polynomial.C (a i t) * (Polynomial.X - Polynomial.C (z i)) ^ t
  let H : Polynomial F := P - ∑ i : Fin k, Q_er i * PP i
  have hQ_deg : Q.natDegree = ∑ j : Fin k, d j := natDegree_prod_X_sub_C_pow _ _ _
  have hH_deg : H = 0 ∨ H.natDegree < Q.natDegree := by
    by_cases hH0 : H = 0
    · exact Or.inl hH0
    · right
      have hterm_lt : ∀ i : Fin k, Q_er i * PP i = 0 ∨ (Q_er i * PP i).natDegree < Q.natDegree := by
        intro i
        by_cases hdi : d i = 0
        · left; simp [PP, hdi]
        · by_cases h0 : Q_er i * PP i = 0
          · exact Or.inl h0
          · right
            have hQer_deg : (Q_er i).natDegree = ∑ j ∈ Finset.univ.erase i, d j :=
              natDegree_prod_X_sub_C_pow _ _ _
            have hPP_deg : (PP i).natDegree ≤ d i - 1 := by
              refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun t ht => ?_
              have hlt : t < d i := Finset.mem_range.mp ht
              calc (Polynomial.C (a i t) * (Polynomial.X - Polynomial.C (z i)) ^ t).natDegree
                  ≤ (Polynomial.C (a i t)).natDegree +
                      ((Polynomial.X - Polynomial.C (z i)) ^ t).natDegree :=
                    Polynomial.natDegree_mul_le
                _ = t := by rw [Polynomial.natDegree_C, zero_add, Polynomial.natDegree_pow,
                    Polynomial.natDegree_X_sub_C, mul_one]
                _ ≤ d i - 1 := by omega
            have hle := Polynomial.natDegree_mul_le (p := Q_er i) (q := PP i)
            rw [hQ_deg, ← Finset.add_sum_erase _ d (Finset.mem_univ i)]
            omega
      have hQpos : 0 < Q.natDegree := by
        by_contra hQ0
        have hQz : Q.natDegree = 0 := by omega
        have hP0 : P = 0 := hdeg.resolve_right (by omega)
        have hS0 : (∑ i : Fin k, Q_er i * PP i) = 0 :=
          Finset.sum_eq_zero fun i _ => (hterm_lt i).resolve_right (by omega)
        exact hH0 (by simp [H, hP0, hS0])
      have hP_le : P.natDegree ≤ Q.natDegree - 1 := by
        rcases hdeg with rfl | hlt
        · simp
        · omega
      have hS_le : (∑ i : Fin k, Q_er i * PP i).natDegree ≤ Q.natDegree - 1 := by
        refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
        rcases hterm_lt i with h0 | hlt
        · simp [h0]
        · omega
      have hH_le : H.natDegree ≤ max P.natDegree (∑ i : Fin k, Q_er i * PP i).natDegree :=
        Polynomial.natDegree_sub_le _ _
      omega
  have hdvd_i : ∀ i : Fin k, (Polynomial.X - Polynomial.C (z i)) ^ (d i) ∣ H := by
    intro i
    let sh : Polynomial F := Polynomial.C (z i) + Polynomial.X
    let unsh : Polynomial F := Polynomial.X - Polynomial.C (z i)
    have hcomp_id : ∀ f : Polynomial F, (f.comp sh).comp unsh = f := by
      intro f
      rw [Polynomial.comp_assoc]
      have hsu : sh.comp unsh = Polynomial.X := by
        simp [sh, unsh]
      rw [hsu, Polynomial.comp_X]
    have hcoeff_zero : ∀ m < d i, (H.comp sh).coeff m = 0 := by
      intro m hm
      have hHsh : H.comp sh = P.comp sh - ∑ j : Fin k, (Q_er j).comp sh * (PP j).comp sh := by
        simp only [H, Polynomial.sub_comp, Polynomial.sum_comp, Polynomial.mul_comp]
      rw [hHsh, Polynomial.coeff_sub, Polynomial.finsetSum_coeff]
      have hsum_single : (∑ j : Fin k, ((Q_er j).comp sh * (PP j).comp sh).coeff m) =
          ((Q_er i).comp sh * (PP i).comp sh).coeff m := by
        refine Finset.sum_eq_single i ?_ (fun h => absurd (Finset.mem_univ i) h)
        intro j _ hji
        have hi_mem : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hji.symm, Finset.mem_univ i⟩
        have hdvd_er : (Polynomial.X - Polynomial.C (z i)) ^ (d i) ∣ Q_er j :=
          Finset.dvd_prod_of_mem _ hi_mem
        have hdvd_sh : Polynomial.X ^ (d i) ∣ (Q_er j).comp sh := by
          obtain ⟨g, hg⟩ := hdvd_er
          refine ⟨g.comp sh, ?_⟩
          rw [hg, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.sub_comp,
            Polynomial.X_comp, Polynomial.C_comp]
          simp [sh]
        obtain ⟨g, hg⟩ := dvd_mul_of_dvd_left hdvd_sh ((PP j).comp sh)
        rw [hg, Polynomial.coeff_X_pow_mul']
        exact if_neg (not_le.mpr hm)
      rw [hsum_single]
      have hQer_sh : (Q_er i).comp sh =
          ∏ j ∈ Finset.univ.erase i, (Polynomial.C (z i - z j) + Polynomial.X) ^ (d j) := by
        simp only [Q_er, Polynomial.prod_comp, Polynomial.pow_comp, Polynomial.sub_comp,
          Polynomial.X_comp, Polynomial.C_comp, sh]
        refine Finset.prod_congr rfl fun j _ => ?_
        congr 1; rw [Polynomial.C_sub]; ring
      have hPP_sh : (PP i).comp sh =
          ∑ t ∈ Finset.range (d i), Polynomial.C (a i t) * Polynomial.X ^ t := by
        simp only [PP, Polynomial.sum_comp, Polynomial.mul_comp, Polynomial.C_comp,
          Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.X_comp, sh]
        refine Finset.sum_congr rfl fun t _ => by simp
      have hPP_coe : ((PP i).comp sh : PowerSeries F) =
          PowerSeries.mk (fun t => if t < d i then a i t else 0) := by
        ext n
        rw [Polynomial.coeff_coe, hPP_sh, PowerSeries.coeff_mk, Polynomial.finsetSum_coeff]
        by_cases hn : n < d i
        · rw [if_pos hn, Finset.sum_eq_single n]
          · simp
          · intro t _ htn; simp [Ne.symm htn]
          · intro h; exact absurd (Finset.mem_range.mpr hn) h
        · rw [if_neg hn]
          refine Finset.sum_eq_zero fun t ht => ?_
          have htn : t ≠ n := by have := Finset.mem_range.mp ht; omega
          simp [Ne.symm htn]
      have heq_m : ((Q_er i).comp sh * (PP i).comp sh).coeff m =
          (P.comp sh).coeff m := by
        rw [← Polynomial.coeff_coe, Polynomial.coe_mul, hPP_coe, hQer_sh]
        exact (ha i m hm).symm
      rw [heq_m, sub_self]
    have hdvd_X : Polynomial.X ^ (d i) ∣ H.comp sh := by
      rw [Polynomial.X_pow_dvd_iff]
      exact hcoeff_zero
    obtain ⟨g, hg⟩ := hdvd_X
    refine ⟨g.comp unsh, ?_⟩
    calc H = (H.comp sh).comp unsh := (hcomp_id H).symm
      _ = (Polynomial.X ^ (d i) * g).comp unsh := by rw [hg]
      _ = (Polynomial.X - Polynomial.C (z i)) ^ (d i) * g.comp unsh := by
        simp [unsh, Polynomial.mul_comp, Polynomial.pow_comp]
  have hQ_dvd_H : Q ∣ H := by
    refine Finset.prod_dvd_of_coprime ?_ (fun i _ => hdvd_i i)
    intro i _ j _ hij
    have hne_z : z j - z i ≠ 0 := sub_ne_zero.mpr (fun h => hij (hz h.symm))
    have hcop1 : IsCoprime (Polynomial.X - Polynomial.C (z i)) (Polynomial.X - Polynomial.C (z j)) := by
      refine ⟨Polynomial.C ((z j - z i)⁻¹), -Polynomial.C ((z j - z i)⁻¹), ?_⟩
      have : Polynomial.C ((z j - z i)⁻¹) * (Polynomial.X - Polynomial.C (z i)) +
          -Polynomial.C ((z j - z i)⁻¹) * (Polynomial.X - Polynomial.C (z j)) =
          Polynomial.C ((z j - z i)⁻¹ * (z j - z i)) := by
        rw [Polynomial.C_mul, Polynomial.C_sub]; ring
      rw [this, inv_mul_cancel₀ hne_z, map_one]
    exact (hcop1.pow_left).pow_right
  have hH_zero : H = 0 := by
    rcases hH_deg with h0 | hlt
    · exact h0
    · by_contra hne
      have hle := Polynomial.natDegree_le_of_dvd hQ_dvd_H hne
      omega
  intro s hs
  have heval0 : H.eval s = 0 := by rw [hH_zero, Polynomial.eval_zero]
  have hQ_ne : (∏ j : Fin k, (s - z j) ^ (d j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (sub_ne_zero.mpr (hs j))
  have hP_eq : P.eval s = ∑ i : Fin k, (Q_er i).eval s * (PP i).eval s := by
    have : P.eval s - ∑ i : Fin k, (Q_er i).eval s * (PP i).eval s = 0 := by
      simpa [H, Polynomial.eval_sub, Polynomial.eval_finsetSum, Polynomial.eval_mul] using heval0
    exact sub_eq_zero.mp this
  rw [hP_eq, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← div_eq_mul_inv]
  have hQ_split : (∏ j : Fin k, (s - z j) ^ (d j)) =
      (s - z i) ^ (d i) * (Q_er i).eval s := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    simp [Q_er, Polynomial.eval_prod]
  have hQer_ne : (Q_er i).eval s ≠ 0 := by
    simp only [Q_er, Polynomial.eval_prod, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C]
    exact Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (sub_ne_zero.mpr (hs j))
  rw [hQ_split, mul_comm ((s - z i) ^ (d i)) ((Q_er i).eval s),
    mul_div_mul_left _ _ hQer_ne]
  simp only [PP, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, div_eq_mul_inv, Finset.sum_mul]

/-- Two strictly monotone maps `Fin M → Fin N` with the same image are equal. -/
private lemma strictMono_fin_eq_of_image_eq {M N : ℕ} {f g : Fin M → Fin N}
    (hf : StrictMono f) (hg : StrictMono g)
    (him : Finset.univ.image f = Finset.univ.image g) : f = g := by
  have haux : ∀ i : ℕ, ∀ hi : i < M, f ⟨i, hi⟩ = g ⟨i, hi⟩ := by
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro hi
      let r : Fin M := ⟨i, hi⟩
      have hf_mem : f r ∈ Finset.univ.image g := him ▸ Finset.mem_image_of_mem f (Finset.mem_univ r)
      obtain ⟨r₂, _, hr₂⟩ := Finset.mem_image.mp hf_mem
      have hge1 : g r ≤ f r := by
        by_contra hlt
        have hr₂lt : r₂ < r := by
          by_contra hnot
          have : r ≤ r₂ := not_lt.mp hnot
          have := hg.monotone this
          rw [hr₂] at this
          exact hlt this
        have heq := ih r₂.1 hr₂lt r₂.2
        have hlt2 : f r₂ < f r := hf hr₂lt
        rw [heq, hr₂] at hlt2
        exact lt_irrefl _ hlt2
      have hg_mem : g r ∈ Finset.univ.image f := him.symm ▸ Finset.mem_image_of_mem g (Finset.mem_univ r)
      obtain ⟨r₁, _, hr₁⟩ := Finset.mem_image.mp hg_mem
      have hge2 : f r ≤ g r := by
        by_contra hlt
        have hr₁lt : r₁ < r := by
          by_contra hnot
          have : r ≤ r₁ := not_lt.mp hnot
          have := hf.monotone this
          rw [hr₁] at this
          exact hlt this
        have heq := ih r₁.1 hr₁lt r₁.2
        have hlt2 : g r₁ < g r := hg hr₁lt
        rw [← heq, hr₁] at hlt2
        exact lt_irrefl _ hlt2
      exact le_antisymm hge2 hge1
  funext r
  exact haux r.1 r.2

/-- Stars-and-bars bound: the number of `M`-tuples in `ℕ^M` summing to `≤ a * M` is
at most `Nat.choose ((a + 1) * M) M ≤ (3 * (a + 1))^M`. -/
private lemma stars_and_bars_card_le {M a : ℕ} (hM : 0 < M) :
    let S := a * M
    let box : Finset (Fin M → Fin (S + 1)) :=
      Finset.univ.filter (fun e => ∑ r : Fin M, (e r).1 ≤ S)
    (box.card : ℝ) ≤ (3 * ((a + 1 : ℕ) : ℝ)) ^ M := by
  intro S box
  have hcard_choose : box.card ≤ Nat.choose (S + M) M := by
    let f (e : Fin M → Fin (S + 1)) (r : Fin M) : Fin (S + M) :=
      if he : ∑ q : Fin M, (e q).1 ≤ S then
        ⟨(∑ q ∈ Finset.univ.filter (· ≤ r), (e q).1) + r.1, by
          have hsub : ∑ q ∈ Finset.univ.filter (· ≤ r), (e q).1 ≤ ∑ q : Fin M, (e q).1 :=
            Finset.sum_le_sum_of_subset (Finset.subset_univ _)
          omega⟩
      else ⟨0, by omega⟩
    have hf_mono : ∀ e ∈ box, StrictMono (f e) := by
      intro e he r₁ r₂ hlt
      have hsum : ∑ q : Fin M, (e q).1 ≤ S := (Finset.mem_filter.mp he).2
      simp only [f, dif_pos hsum, Fin.lt_def]
      have hsub : Finset.univ.filter (· ≤ r₁) ⊆ Finset.univ.filter (· ≤ r₂) := by
        intro q hq
        rw [Finset.mem_filter] at hq ⊢
        exact ⟨Finset.mem_univ q, le_trans hq.2 (le_of_lt hlt)⟩
      have hle : ∑ q ∈ Finset.univ.filter (· ≤ r₁), (e q).1 ≤
          ∑ q ∈ Finset.univ.filter (· ≤ r₂), (e q).1 :=
        Finset.sum_le_sum_of_subset hsub
      have hr : r₁.1 < r₂.1 := hlt
      omega
    let φ (e : Fin M → Fin (S + 1)) : Finset (Fin (S + M)) := Finset.univ.image (f e)
    have hmaps : Set.MapsTo φ (box : Set _)
        (Finset.powersetCard M (Finset.univ : Finset (Fin (S + M))) : Set _) := by
      intro e he
      rw [Finset.mem_coe, Finset.mem_powersetCard]
      refine ⟨Finset.subset_univ _, ?_⟩
      rw [Finset.card_image_of_injective _ (hf_mono e he).injective, Finset.card_fin]
    have hinj : Set.InjOn φ (box : Set _) := by
      intro e₁ he₁ e₂ he₂ heq
      have hfeq : f e₁ = f e₂ :=
        strictMono_fin_eq_of_image_eq (hf_mono e₁ he₁) (hf_mono e₂ he₂) heq
      have hsum₁ : ∑ q : Fin M, (e₁ q).1 ≤ S := (Finset.mem_filter.mp he₁).2
      have hsum₂ : ∑ q : Fin M, (e₂ q).1 ≤ S := (Finset.mem_filter.mp he₂).2
      have hpref : ∀ r : Fin M,
          ∑ q ∈ Finset.univ.filter (· ≤ r), (e₁ q).1 =
          ∑ q ∈ Finset.univ.filter (· ≤ r), (e₂ q).1 := by
        intro r
        have hv := congrArg Fin.val (congrFun hfeq r)
        simp only [f, dif_pos hsum₁, dif_pos hsum₂] at hv
        omega
      funext r
      apply Fin.ext
      rcases r with ⟨i, hi⟩
      cases i with
      | zero =>
        have hfilt0 : Finset.univ.filter (· ≤ (⟨0, hi⟩ : Fin M)) = {⟨0, hi⟩} := by
          ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro hq; exact Fin.ext (Nat.eq_zero_of_le_zero hq)
          · intro hq; rw [hq]
        have := hpref ⟨0, hi⟩
        simpa [hfilt0] using this
      | succ j =>
        let r1 : Fin M := ⟨j, by omega⟩
        let r2 : Fin M := ⟨j + 1, hi⟩
        have hfilt_split : Finset.univ.filter (· ≤ r2) =
            insert r2 (Finset.univ.filter (· ≤ r1)) := by
          ext q
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.le_def, Fin.ext_iff, r1, r2]
          omega
        have hnotmem : r2 ∉ Finset.univ.filter (· ≤ r1) := by
          simp [Fin.le_def, r1, r2]
        have h1 := hpref r1
        have h2 := hpref r2
        rw [hfilt_split, Finset.sum_insert hnotmem, Finset.sum_insert hnotmem] at h2
        change (e₁ r2).1 = (e₂ r2).1
        omega
    calc box.card
        ≤ (Finset.powersetCard M (Finset.univ : Finset (Fin (S + M)))).card :=
          Finset.card_le_card_of_injOn φ hmaps hinj
      _ = Nat.choose (S + M) M := by simp
  have hcast : (box.card : ℝ) ≤ (Nat.choose ((a + 1) * M) M : ℝ) := by
    have hSM : S + M = (a + 1) * M := by dsimp only [S]; ring
    rw [← hSM]
    exact Nat.cast_le.mpr hcard_choose
  have hpos_a1 : (0 : ℝ) < ((a + 1 : ℕ) : ℝ) := by positivity
  let x : ℝ := 1 / ((a + 1 : ℕ) : ℝ)
  have hx_pos : 0 < x := by positivity
  have hterm_le : (Nat.choose ((a + 1) * M) M : ℝ) * x ^ M ≤ (1 + x) ^ ((a + 1) * M) := by
    rw [add_comm (1 : ℝ) x, add_pow]
    have hM_mem : M ∈ Finset.range ((a + 1) * M + 1) := by
      rw [Finset.mem_range]
      have : 1 * M ≤ (a + 1) * M := Nat.mul_le_mul_right M (Nat.succ_pos a)
      omega
    have hle := Finset.single_le_sum
      (f := fun k => x ^ k * (1 : ℝ) ^ ((a + 1) * M - k) * (Nat.choose ((a + 1) * M) k : ℝ))
      (fun k _ => by positivity) hM_mem
    simpa [one_pow, mul_one, mul_comm] using hle
  have hexp_le : (1 + x) ^ ((a + 1) * M) ≤ (3 : ℝ) ^ M := by
    have h1 : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
    have h2 : (1 + x) ^ ((a + 1) * M) ≤ (Real.exp x) ^ ((a + 1) * M) :=
      pow_le_pow_left₀ (by positivity) h1 _
    have h3 : (Real.exp x) ^ ((a + 1) * M) = (Real.exp 1) ^ M := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
      congr 1
      simp only [x, Nat.cast_mul]
      field_simp [ne_of_gt hpos_a1]
    have h4 : (Real.exp 1) ^ M ≤ (3 : ℝ) ^ M := by
      refine pow_le_pow_left₀ (le_of_lt (Real.exp_pos 1)) ?_ M
      linarith [Real.exp_one_lt_d9]
    exact le_trans h2 (h3 ▸ h4)
  have hmul : (Nat.choose ((a + 1) * M) M : ℝ) ≤ (3 * ((a + 1 : ℕ) : ℝ)) ^ M := by
    have hcomb : (Nat.choose ((a + 1) * M) M : ℝ) * x ^ M ≤ (3 : ℝ) ^ M :=
      le_trans hterm_le hexp_le
    have hmul' := mul_le_mul_of_nonneg_right hcomb (pow_nonneg (le_of_lt hpos_a1) M)
    have hcancel : x ^ M * ((a + 1 : ℕ) : ℝ) ^ M = 1 := by
      rw [← mul_pow, one_div_mul_cancel (ne_of_gt hpos_a1), one_pow]
    rw [mul_assoc, hcancel, mul_one, ← mul_pow] at hmul'
    exact hmul'
  exact le_trans hcast hmul

/-- Over any infinite field `F`, there exist `D + 1` distinct evaluation points outside any
finite forbidden set `S` and Lagrange basis polynomials recovering every polynomial of
degree `≤ D`. -/
private lemma lagrange_coeff_decomp {F : Type} [Field F] [Infinite F]
    (D : ℕ) (S : Finset F) :
    ∃ (w : Fin (D + 1) → F) (L : Fin (D + 1) → Polynomial F),
      Function.Injective w ∧
      (∀ t : Fin (D + 1), w t ∉ S) ∧
      ∀ P : Polynomial F, P.natDegree ≤ D →
        P = ∑ t : Fin (D + 1), Polynomial.C (P.eval (w t)) * L t := by
  have hex_pts : ∀ m : ℕ, ∃ w : Fin m → F, Function.Injective w ∧ ∀ t : Fin m, w t ∉ S := by
    intro m
    induction m with
    | zero => exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    | succ n ih =>
      obtain ⟨w, hw_inj, hw_not⟩ := ih
      obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset (S ∪ Finset.univ.image w)
      have hxS : x ∉ S := fun h => hx (Finset.mem_union_left _ h)
      have hxw : ∀ i : Fin n, w i ≠ x := fun i hi =>
        hx (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩))
      refine ⟨Fin.snoc w x, ?_, ?_⟩
      · intro i j
        refine Fin.lastCases ?_ ?_ i <;> refine Fin.lastCases ?_ ?_ j
        · intro _; rfl
        · intro j' hij; simp only [Fin.snoc_last, Fin.snoc_castSucc] at hij
          exact absurd hij.symm (hxw j')
        · intro i' hij; simp only [Fin.snoc_last, Fin.snoc_castSucc] at hij
          exact absurd hij (hxw i')
        · intro i' j' hij; simp only [Fin.snoc_castSucc] at hij
          exact congrArg Fin.castSucc (hw_inj hij)
      · intro i
        refine Fin.lastCases ?_ ?_ i
        · simpa using hxS
        · intro i'; simpa using hw_not i'
  obtain ⟨w, hw_inj, hw_not⟩ := hex_pts (D + 1)
  let L (t : Fin (D + 1)) : Polynomial F :=
    ∏ s ∈ Finset.univ.erase t, Polynomial.C ((w t - w s)⁻¹) * (Polynomial.X - Polynomial.C (w s))
  refine ⟨w, L, hw_inj, hw_not, fun P hPdeg => ?_⟩
  have hL_deg : ∀ t : Fin (D + 1), (L t).natDegree ≤ D := by
    intro t
    calc (L t).natDegree
        ≤ ∑ s ∈ Finset.univ.erase t,
            (Polynomial.C ((w t - w s)⁻¹) * (Polynomial.X - Polynomial.C (w s))).natDegree :=
          Polynomial.natDegree_prod_le _ _
      _ ≤ ∑ s ∈ Finset.univ.erase t, 1 := by
          refine Finset.sum_le_sum fun s _ => ?_
          calc (Polynomial.C ((w t - w s)⁻¹) * (Polynomial.X - Polynomial.C (w s))).natDegree
              ≤ (Polynomial.C ((w t - w s)⁻¹)).natDegree +
                  (Polynomial.X - Polynomial.C (w s)).natDegree := Polynomial.natDegree_mul_le
            _ = 1 := by simp
      _ = D := by simp
  have hL_self : ∀ t : Fin (D + 1), (L t).eval (w t) = 1 := by
    intro t
    simp only [L, Polynomial.eval_prod, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_sub, Polynomial.eval_X]
    refine Finset.prod_eq_one fun s hs => ?_
    have hne : w t - w s ≠ 0 :=
      sub_ne_zero.mpr (fun h => (Finset.ne_of_mem_erase hs) (hw_inj h.symm))
    exact inv_mul_cancel₀ hne
  have hL_other : ∀ t r : Fin (D + 1), t ≠ r → (L t).eval (w r) = 0 := by
    intro t r htr
    simp only [L, Polynomial.eval_prod, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_sub, Polynomial.eval_X]
    refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨htr.symm, Finset.mem_univ r⟩) ?_
    simp
  let Δ : Polynomial F := P - ∑ t : Fin (D + 1), Polynomial.C (P.eval (w t)) * L t
  have hΔ_deg : Δ.natDegree ≤ D := by
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le hPdeg ?_)
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun t _ => ?_
    calc (Polynomial.C (P.eval (w t)) * L t).natDegree
        ≤ (Polynomial.C (P.eval (w t))).natDegree + (L t).natDegree := Polynomial.natDegree_mul_le
      _ ≤ D := by simpa using hL_deg t
  have hΔ_zero_at : ∀ r : Fin (D + 1), Δ.eval (w r) = 0 := by
    intro r
    simp only [Δ, Polynomial.eval_sub, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C]
    rw [Finset.sum_eq_single r]
    · rw [hL_self r, mul_one, sub_self]
    · intro t _ htr; rw [hL_other t r htr, mul_zero]
    · intro h; exact absurd (Finset.mem_univ r) h
  have hΔ_zero : Δ = 0 := by
    by_contra hne
    have hsub : Finset.univ.image w ⊆ Δ.roots.toFinset := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨r, _, rfl⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hne]
      exact hΔ_zero_at r
    have hcard1 : (Finset.univ.image w).card = D + 1 := by
      rw [Finset.card_image_of_injective _ hw_inj, Finset.card_fin]
    have hcard2 : Δ.roots.toFinset.card ≤ Δ.natDegree :=
      le_trans (Multiset.toFinset_card_le _) (Polynomial.card_roots' Δ)
    have hcard3 : D + 1 ≤ D := by
      calc D + 1 = (Finset.univ.image w).card := hcard1.symm
        _ ≤ Δ.roots.toFinset.card := Finset.card_le_card hsub
        _ ≤ Δ.natDegree := hcard2
        _ ≤ D := hΔ_deg
    omega
  exact sub_eq_zero.mp hΔ_zero

/-! ### Module 4: Single-factor fusion, `eq:one-more-leg` beta-lower bound -/

/-- Proof-irrelevant cast between `StrictPart a` and `StrictPart b` preserving the underlying `Finset ℕ`. -/
@[reducible]
private def castPart {a b : ℕ} (hab : a = b) (I : StrictPart a) : StrictPart b :=
  ⟨I.1, I.2.trans hab⟩

private lemma castPart_eq_iff {a b : ℕ} (hab : a = b) (I J : StrictPart a) :
    castPart hab I = castPart hab J ↔ I = J := by
  simp [castPart, Subtype.ext_iff]

/-- Build a `Fin (k + 1)` tuple of strict partitions from `Fin k` and `Fin.last k`. -/
private def snocPart {k : ℕ} {h : Fin k → ℕ} {g : ℕ}
    (I : ∀ j : Fin k, StrictPart (h j)) (J : StrictPart g) :
    ∀ s : Fin (k + 1), StrictPart ((Fin.snoc h g : Fin (k + 1) → ℕ) s) :=
  Fin.lastCases
    (motive := fun s => StrictPart ((Fin.snoc h g : Fin (k + 1) → ℕ) s))
    (castPart (by simp) J)
    (fun j => castPart (by simp) (I j))

private lemma snocPart_castSucc_val {k : ℕ} {h : Fin k → ℕ} {g : ℕ}
    (I : ∀ j : Fin k, StrictPart (h j)) (J : StrictPart g) (j : Fin k) :
    (snocPart I J (Fin.castSucc j)).1 = (I j).1 := by
  simp [snocPart, castPart]

private lemma snocPart_last_val {k : ℕ} {h : Fin k → ℕ} {g : ℕ}
    (I : ∀ j : Fin k, StrictPart (h j)) (J : StrictPart g) :
    (snocPart I J (Fin.last k)).1 = J.1 := by
  simp [snocPart, castPart]

/-- Update a `Fin k` tuple of strict partitions at site `i` to energy `e_i`. -/
private def updatePart {k : ℕ} {h : Fin k → ℕ} (I : ∀ j : Fin k, StrictPart (h j))
    (i : Fin k) {e_i : ℕ} (E : StrictPart e_i) :
    ∀ j : Fin k, StrictPart (Function.update h i e_i j) :=
  fun j =>
    if hj : j = i then
      castPart (by subst hj; simp) E
    else
      castPart (by simp [hj]) (I j)

private lemma updatePart_self_val {k : ℕ} {h : Fin k → ℕ} (I : ∀ j : Fin k, StrictPart (h j))
    (i : Fin k) {e_i : ℕ} (E : StrictPart e_i) :
    (updatePart I i E i).1 = E.1 := by
  simp [updatePart]

private lemma updatePart_ne_val {k : ℕ} {h : Fin k → ℕ} (I : ∀ j : Fin k, StrictPart (h j))
    (i : Fin k) {e_i : ℕ} (E : StrictPart e_i) {j : Fin k} (hj : j ≠ i) :
    (updatePart I i E j).1 = (I j).1 := by
  simp [updatePart, hj]

/-- Mode-wise linear equivalence scaling a `piTensorObj` by a nonzero scalar `a ≠ 0`. -/
private noncomputable def piTensorObj_smul_linEquiv {K : Type} [Field K] {d : ℕ} (hd : 0 < d)
    (α : Fin d → Type) [∀ s, Fintype (α s)] (c : (∀ s, α s) → K) {a : K} (ha : a ≠ 0) :
    TensorLinEquiv (piTensorObj K α (fun idx => a * c idx)) (piTensorObj K α c) where
  equiv s :=
    if s = ⟨0, hd⟩ then
      LinearEquiv.ofLinearMap (a⁻¹ • LinearMap.id) (a • LinearMap.id)
        (by ext v x; simp [inv_mul_cancel_left₀ ha])
        (by ext v x; simp [mul_inv_cancel_left₀ ha])
    else LinearEquiv.refl K _
  map_t := by
    let s0 : Fin d := ⟨0, hd⟩
    simp only [map_sum, map_smul, PiTensorProduct.map_tprod]
    refine Finset.sum_congr rfl fun idx _ => ?_
    have h1 : (fun s : Fin d =>
        (if s = s0 then
          LinearEquiv.ofLinearMap (a⁻¹ • (LinearMap.id : (α s → K) →ₗ[K] (α s → K)))
            (a • LinearMap.id)
            (by ext v x; simp [inv_mul_cancel_left₀ ha])
            (by ext v x; simp [mul_inv_cancel_left₀ ha])
        else LinearEquiv.refl K (α s → K)).toLinearMap (Pi.single (idx s) (1 : K))) =
        Function.update (fun s => (Pi.single (idx s) (1 : K) : α s → K))
          s0 (a⁻¹ • (Pi.single (idx s0) (1 : K) : α s0 → K)) := by
      funext s; by_cases hs : s = s0
      · subst hs; simp [LinearEquiv.ofLinearMap]
      · simp [hs]
    rw [h1, MultilinearMap.map_update_smul, Function.update_eq_self, smul_smul,
      mul_comm (a * c idx), ← mul_assoc, inv_mul_cancel₀ ha, one_mul]

/-- Two polynomials over an infinite field that agree outside a finite set are equal. -/
private lemma poly_eq_of_eval_eq_cofinite {F : Type} [Field F] [Infinite F]
    (p q : Polynomial F) (S : Finset F) (h : ∀ x : F, x ∉ S → p.eval x = q.eval x) :
    p = q := by
  by_contra hne
  have hsub : p - q ≠ 0 := sub_ne_zero.mpr hne
  obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset (S ∪ (p - q).roots.toFinset)
  have hxS : x ∉ S := fun hm => hx (Finset.mem_union_left _ hm)
  have hxr : x ∉ (p - q).roots.toFinset := fun hm => hx (Finset.mem_union_right _ hm)
  have hev : (p - q).eval x = 0 := by rw [Polynomial.eval_sub, h x hxS, sub_self]
  exact hxr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hsub).mpr hev))

/-- Shifting a polynomial by `C c + X` preserves `natDegree`. -/
private lemma natDegree_comp_C_add_X {F : Type} [Field F] (p : Polynomial F) (c : F) :
    (p.comp (Polynomial.C c + Polynomial.X)).natDegree = p.natDegree := by
  have hdeg1 : (Polynomial.C c + Polynomial.X).natDegree = 1 := by
    rw [add_comm]; exact Polynomial.natDegree_X_add_C c
  rw [Polynomial.natDegree_comp, hdeg1, mul_one]

/-- Coefficient of a finite product of power series. -/
private lemma powerSeries_coeff_finset_prod {R : Type} [CommSemiring R] {M : ℕ}
    (f : Fin M → PowerSeries R) (N : ℕ) :
    PowerSeries.coeff N (∏ ρ : Fin M, f ρ) =
      ∑ n : Fin M → Fin (N + 1),
        if ∑ ρ : Fin M, (n ρ).1 = N then ∏ ρ : Fin M, PowerSeries.coeff (n ρ).1 (f ρ) else 0 := by
  induction M generalizing N with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty, PowerSeries.coeff_one]
    have huniq : (Finset.univ : Finset (Fin 0 → Fin (N + 1))) = {Fin.elim0} := by
      ext g; simp [funext_iff]
    rw [huniq, Finset.sum_singleton]
    simp only [Finset.sum_empty]
    by_cases hN : N = 0
    · subst hN; simp
    · simp [hN, Ne.symm hN]
  | succ m ih =>
    rw [Fin.prod_univ_castSucc, PowerSeries.coeff_mul]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
      PowerSeries.coeff i (∏ r : Fin m, f (Fin.castSucc r)) * PowerSeries.coeff j (f (Fin.last m)))]
    simp_rw [ih]
    let e : (Fin (m + 1) → Fin (N + 1)) ≃ ((Fin m → Fin (N + 1)) × Fin (N + 1)) :=
      { toFun := fun n => (Fin.init n, n (Fin.last m))
        invFun := fun p => Fin.snoc p.1 p.2
        left_inv := fun n => by
          funext i; refine Fin.lastCases ?_ ?_ i <;> simp [Fin.init, Fin.snoc]
        right_inv := fun ⟨g, a⟩ => by
          ext i <;> simp [Fin.init, Fin.snoc] }
    symm
    rw [Fintype.sum_equiv e _ (fun p =>
        if (∑ ρ : Fin m, (p.1 ρ).1) + p.2.1 = N then
          (∏ ρ : Fin m, PowerSeries.coeff (p.1 ρ).1 (f (Fin.castSucc ρ))) *
            PowerSeries.coeff p.2.1 (f (Fin.last m))
        else 0) (fun n => by
      dsimp only [e]
      rw [Fin.sum_univ_castSucc, Fin.prod_univ_castSucc]
      rfl)]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    rw [← Fin.sum_univ_eq_sum_range (fun b =>
      (∑ n : Fin m → Fin (b + 1),
        if ∑ ρ : Fin m, (n ρ).1 = b then
          ∏ ρ : Fin m, PowerSeries.coeff (n ρ).1 (f (Fin.castSucc ρ))
        else 0) * PowerSeries.coeff (N - b) (f (Fin.last m)))]
    let rev : Fin (N + 1) ≃ Fin (N + 1) := Fin.revPerm
    symm
    refine Fintype.sum_equiv rev _ _ fun b => ?_
    dsimp only [rev]
    have hrev : (Fin.revPerm b).1 = N - b.1 := by simp [Fin.val_rev]
    simp_rw [hrev]
    rw [Finset.sum_mul]
    let emb : (Fin m → Fin (b.1 + 1)) → (Fin m → Fin (N + 1)) :=
      fun g ρ => ⟨(g ρ).1, by have := (g ρ).2; have := b.2; omega⟩
    have hemb_inj : Function.Injective emb := by
      intro g₁ g₂ h; funext ρ
      have := congrArg Fin.val (congrFun h ρ)
      exact Fin.ext this
    have hRHS_filter :
        (∑ g : Fin m → Fin (N + 1),
          if (∑ ρ : Fin m, (g ρ).1) + (N - b.1) = N then
            (∏ ρ : Fin m, PowerSeries.coeff (g ρ).1 (f (Fin.castSucc ρ))) *
              PowerSeries.coeff (N - b.1) (f (Fin.last m))
          else 0) =
        ∑ g ∈ Finset.univ.image emb,
          if (∑ ρ : Fin m, (g ρ).1) + (N - b.1) = N then
            (∏ ρ : Fin m, PowerSeries.coeff (g ρ).1 (f (Fin.castSucc ρ))) *
              PowerSeries.coeff (N - b.1) (f (Fin.last m))
          else 0 := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun g _ hg => ?_
      split_ifs with hsum
      · exfalso
        apply hg
        rw [Finset.mem_image]
        have hsum_eq : ∑ ρ : Fin m, (g ρ).1 = b.1 := by have := b.2; omega
        refine ⟨fun ρ => ⟨(g ρ).1, by
          have hle : (g ρ).1 ≤ ∑ r : Fin m, (g r).1 :=
            Finset.single_le_sum (f := fun r => (g r).1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ ρ)
          omega⟩, Finset.mem_univ _, ?_⟩
        funext ρ; exact Fin.ext rfl
      · rfl
    rw [hRHS_filter, Finset.sum_image (fun x _ y _ h => hemb_inj h)]
    refine Finset.sum_congr rfl fun g _ => ?_
    have hiff : (∑ ρ : Fin m, (emb g ρ).1) + (N - b.1) = N ↔ ∑ ρ : Fin m, (g ρ).1 = b.1 := by
      have := b.2
      change (∑ ρ : Fin m, (g ρ).1) + (N - b.1) = N ↔ _
      omega
    by_cases hcond : ∑ ρ : Fin m, (g ρ).1 = b.1
    · rw [if_pos hcond, if_pos (hiff.mpr hcond)]
    · rw [if_neg hcond, zero_mul, if_neg (mt hiff.mp hcond)]

/-- Single-factor cluster fusion at `s = z i + w` combining `cauchy_cluster_fusion (1)` with
`pfaffianList_rational_clear`. Used in both `eq:one-more-leg` (Module 4) and Lagrange
extraction of `Θ_h` (Module 5). -/
private lemma cauchy_single_fusion {F : Type} [Field F] [Infinite F] {k : ℕ}
    (z : Fin k → F) (hz : Function.Injective z) (i : Fin k) (h : Fin k → ℕ) (g : ℕ)
    (P_hg : (∀ s : Fin (k + 1), StrictPart ((Fin.snoc h g : Fin (k + 1) → ℕ) s)) → Polynomial F)
    (hP_eval : ∀ (I : ∀ s : Fin (k + 1), StrictPart ((Fin.snoc h g : Fin (k + 1) → ℕ) s)) (s : F),
      (∀ j : Fin k, s ≠ z j) →
      (P_hg I).eval s =
        (∏ j : Fin k, (s - z j) ^ ((h j + g) / 2)) *
          pfaffianList (cauchyPairEntry (Fin.snoc z s)) (cauchyVerts I))
    (hP_deg : ∀ I, P_hg I = 0 ∨
      (P_hg I).natDegree ≤ ∑ j : Fin k, (h j + g) / 2) :
    let twoPtFusion := Classical.choose cauchy_cluster_fusion
    let H_sum : ℕ := (∑ j : Fin k, h j) + g
    let S_other : ℕ := ∑ j ∈ Finset.univ.erase i, h j
    let R_i : Polynomial F :=
      ∏ j ∈ Finset.univ.erase i, (Polynomial.C (z i - z j) + Polynomial.X) ^ ((h j + g) / 2)
    ∃ (ε_perm : ℤ) (Q_fus : Polynomial F)
      (P_fus : (∀ s : Fin (k + 1), StrictPart ((Fin.snoc h g : Fin (k + 1) → ℕ) s)) → Polynomial F),
      (ε_perm = 1 ∨ ε_perm = -1) ∧
      Q_fus.eval 0 ≠ 0 ∧
      Q_fus.natDegree ≤ (k + 1) * (k + 1) * (H_sum / 2) ∧
      (∀ (I : ∀ j : Fin k, StrictPart (h j)) (J : StrictPart g),
        let IJ := snocPart I J
        let S_I : PowerSeries F := PowerSeries.mk (fun n : ℕ =>
          if _h2n : S_other ≤ 2 * n then
            let e_i := 2 * n - S_other
            (ε_perm : F) * ∑ E : StrictPart e_i,
              pfaffianList (cauchyPairEntry z) (cauchyVerts (updatePart I i E)) *
                (twoPtFusion e_i g (h i) (I i) J E : F)
          else 0)
        (∀ w : F, (∀ j : Fin k, z i + w ≠ z j) →
          Q_fus.eval w ≠ 0 ∧
          (P_fus IJ).eval w = Q_fus.eval w * w ^ (H_sum / 2) *
            pfaffianList (cauchyPairEntry (Fin.snoc z (z i + w))) (cauchyVerts IJ)) ∧
        (P_fus IJ : PowerSeries F) = (Q_fus : PowerSeries F) * S_I ∧
        ((P_hg IJ).comp (Polynomial.C (z i) + Polynomial.X) : PowerSeries F) *
            PowerSeries.X ^ (H_sum / 2 - (h i + g) / 2) =
          (R_i : PowerSeries F) * S_I ∧
        (P_fus IJ).natDegree ≤ Q_fus.natDegree + H_sum / 2) := by
  intro twoPtFusion H_sum S_other R_i
  have hspec := Classical.choose_spec cauchy_cluster_fusion
  let blk : Fin (k + 1) → Fin k := Fin.lastCases i (fun j => j)
  let α : Fin (k + 1) → F := Fin.lastCases (1 : F) (fun _ => 0)
  have hα : ∀ a b : Fin (k + 1), blk a = blk b → a ≠ b → α a ≠ α b := by
    intro a b
    refine Fin.lastCases ?_ ?_ a <;> refine Fin.lastCases ?_ ?_ b
    · intro _ hne; exact absurd rfl hne
    · intro j _ _; simp [α]
    · intro j _ _; simp [α]
    · intro j₁ j₂ hblk hne
      simp only [blk, Fin.lastCases_castSucc] at hblk
      exact absurd (congrArg Fin.castSucc hblk) hne
  obtain ⟨ε_perm, I_fusion, hε, _, hsing, hpair, hmain⟩ :=
    hspec.1 F blk α hα (Fin.snoc h g)
  obtain ⟨hQ0_raw, hQw_raw, P_fus, hPfus⟩ := hmain z hz
  let Q_fus : Polynomial F :=
    ∏ x ∈ Finset.univ.filter (fun x : Fin (k + 1) × Fin (k + 1) => x.1 < x.2 ∧ blk x.1 ≠ blk x.2),
      (Polynomial.C (z (blk x.1) - z (blk x.2)) +
        Polynomial.C (α x.1 - α x.2) * Polynomial.X) ^ ((∑ a : Fin (k + 1), Fin.snoc h g a) / 2)
  have hQ0 : Q_fus.eval 0 ≠ 0 := hQ0_raw
  have hQw : ∀ w : F, Function.Injective (fun a => z (blk a) + w * α a) → Q_fus.eval w ≠ 0 := hQw_raw
  have hsum_eq : ∑ a : Fin (k + 1), Fin.snoc h g a = H_sum := by
    rw [Fin.sum_univ_castSucc]
    simp [H_sum]
  have hQdeg : Q_fus.natDegree ≤ (k + 1) * (k + 1) * (H_sum / 2) := by
    calc Q_fus.natDegree
        ≤ ∑ x ∈ Finset.univ.filter (fun x : Fin (k + 1) × Fin (k + 1) => x.1 < x.2 ∧ blk x.1 ≠ blk x.2),
            ((Polynomial.C (z (blk x.1) - z (blk x.2)) +
              Polynomial.C (α x.1 - α x.2) * Polynomial.X) ^
              ((∑ a : Fin (k + 1), Fin.snoc h g a) / 2)).natDegree :=
          Polynomial.natDegree_prod_le _ _
      _ ≤ ∑ x ∈ Finset.univ.filter (fun x : Fin (k + 1) × Fin (k + 1) => x.1 < x.2 ∧ blk x.1 ≠ blk x.2),
            (H_sum / 2) := by
          refine Finset.sum_le_sum fun x _ => ?_
          rw [hsum_eq]
          calc ((Polynomial.C (z (blk x.1) - z (blk x.2)) +
                Polynomial.C (α x.1 - α x.2) * Polynomial.X) ^ (H_sum / 2)).natDegree
              ≤ (H_sum / 2) * (Polynomial.C (z (blk x.1) - z (blk x.2)) +
                  Polynomial.C (α x.1 - α x.2) * Polynomial.X).natDegree :=
                Polynomial.natDegree_pow_le
            _ ≤ (H_sum / 2) * 1 := by
                refine Nat.mul_le_mul_left _ ?_
                refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) ?_)
                calc (Polynomial.C (α x.1 - α x.2) * Polynomial.X).natDegree
                    ≤ (Polynomial.C (α x.1 - α x.2)).natDegree + Polynomial.X.natDegree :=
                      Polynomial.natDegree_mul_le
                  _ ≤ 1 := by simp
            _ = H_sum / 2 := mul_one _
      _ = (Finset.univ.filter (fun x : Fin (k + 1) × Fin (k + 1) =>
            x.1 < x.2 ∧ blk x.1 ≠ blk x.2)).card * (H_sum / 2) := by simp
      _ ≤ ((k + 1) * (k + 1)) * (H_sum / 2) := by
          refine Nat.mul_le_mul_right _ ?_
          calc (Finset.univ.filter _).card ≤ (Finset.univ : Finset (Fin (k + 1) × Fin (k + 1))).card :=
                Finset.card_le_card (Finset.filter_subset _ _)
            _ = (k + 1) * (k + 1) := by simp
  refine ⟨ε_perm, Q_fus, P_fus, hε, hQ0, hQdeg, fun I J => ?_⟩
  let IJ := snocPart I J
  let S_I : PowerSeries F := PowerSeries.mk (fun n : ℕ =>
    if h2n : S_other ≤ 2 * n then
      let e_i := 2 * n - S_other
      (ε_perm : F) * ∑ E : StrictPart e_i,
        pfaffianList (cauchyPairEntry z) (cauchyVerts (updatePart I i E)) *
          (twoPtFusion e_i g (h i) (I i) J E : F)
    else 0)
  have hpts_eq : ∀ w : F, (fun a : Fin (k + 1) => z (blk a) + w * α a) = Fin.snoc z (z i + w) := by
    intro w; funext a
    refine Fin.lastCases ?_ ?_ a
    · simp [blk, α]
    · intro j; simp [blk, α]
  have hinj_iff : ∀ w : F,
      Function.Injective (fun a : Fin (k + 1) => z (blk a) + w * α a) ↔
        ∀ j : Fin k, z i + w ≠ z j := by
    intro w
    rw [hpts_eq w]
    constructor
    · intro hinj j heq
      exact Fin.castSucc_ne_last j (hinj (by simp [heq]))
    · intro hne a b
      refine Fin.lastCases ?_ ?_ a <;> refine Fin.lastCases ?_ ?_ b
      · intro _; rfl
      · intro j hab; simp only [Fin.snoc_last, Fin.snoc_castSucc] at hab; exact absurd hab (hne j)
      · intro j hab; simp only [Fin.snoc_last, Fin.snoc_castSucc] at hab; exact absurd hab.symm (hne j)
      · intro j₁ j₂ hab; simp only [Fin.snoc_castSucc] at hab; exact congrArg Fin.castSucc (hz hab)
  have heval_w : ∀ w : F, (∀ j : Fin k, z i + w ≠ z j) →
      Q_fus.eval w ≠ 0 ∧
      (P_fus IJ).eval w = Q_fus.eval w * w ^ (H_sum / 2) *
        pfaffianList (cauchyPairEntry (Fin.snoc z (z i + w))) (cauchyVerts IJ) := by
    intro w hw
    have hinj := (hinj_iff w).mpr hw
    refine ⟨hQw w hinj, ?_⟩
    have h2 : (P_fus IJ).eval w = Q_fus.eval w * w ^ ((∑ a : Fin (k + 1), Fin.snoc h g a) / 2) *
        pfaffianList (cauchyPairEntry (fun a => z (blk a) + w * α a)) (cauchyVerts IJ) :=
      (hPfus IJ).2.1 w hinj
    rw [hpts_eq w, hsum_eq] at h2
    exact h2
  have hPS_eq : (P_fus IJ : PowerSeries F) = (Q_fus : PowerSeries F) * S_I := by
    have hraw := (hPfus IJ).2.2
    rw [hraw]
    congr 1
    ext n
    simp only [PowerSeries.coeff_mk, S_I]
    -- Simplify the sum over `e : Fin k → Fin (2*n + 1)` using `hsing` and `hpair`
    have hsing_j : ∀ (j : Fin k) (hji : j ≠ i) (e_j : ℕ) (E_j : StrictPart e_j),
        I_fusion j e_j (fun a => IJ a.1) E_j =
          if E_j.1 = (I j).1 then 1 else 0 := by
      intro j hji e_j E_j
      have h_s : ∀ a : Fin (k + 1), blk a = j ↔ a = Fin.castSucc j := by
        intro a
        refine Fin.lastCases ?_ ?_ a
        · simp [blk, Ne.symm hji, (Fin.castSucc_ne_last j).symm]
        · intro r; simp [blk, Fin.castSucc_inj]
      have hα0 : α (Fin.castSucc j) = 0 := by simp [α]
      have hres := hsing j (Fin.castSucc j) h_s hα0 e_j (fun a => IJ a.1) E_j
      rw [hres, snocPart_castSucc_val]
    have hpair_i : ∀ (e_i : ℕ) (E_i : StrictPart e_i),
        I_fusion i e_i (fun a => IJ a.1) E_i =
          (twoPtFusion e_i g (h i) (I i) J E_i : F) := by
      intro e_i E_i
      have h_p : ∀ a : Fin (k + 1), blk a = i ↔ a = Fin.castSucc i ∨ a = Fin.last k := by
        intro a
        refine Fin.lastCases ?_ ?_ a
        · simp [blk]
        · intro r; simp [blk, Fin.castSucc_inj, Fin.castSucc_ne_last]
      have hlt : Fin.castSucc i < Fin.last k := Fin.castSucc_lt_last i
      have hα0 : α (Fin.castSucc i) = 0 := by simp [α]
      have hα1 : α (Fin.last k) = 1 := by simp [α]
      have hres := hpair i (Fin.castSucc i) (Fin.last k) hlt h_p hα0 hα1 e_i (fun a => IJ a.1) E_i
      rw [hres]
      have hcast_eq : ∀ (a₁ a₂ b₁ b₂ : ℕ) (ha : a₁ = a₂) (hb : b₁ = b₂)
          (A : StrictPart a₁) (B : StrictPart b₁),
          twoPtFusion e_i b₁ a₁ A B E_i =
            twoPtFusion e_i b₂ a₂ (castPart ha A) (castPart hb B) E_i := by
        rintro _ _ _ _ rfl rfl A B; rfl
      have h1 := hcast_eq ((Fin.snoc h g : Fin (k + 1) → ℕ) (Fin.castSucc i)) (h i)
        ((Fin.snoc h g : Fin (k + 1) → ℕ) (Fin.last k)) g
        (by simp) (by simp) (IJ (Fin.castSucc i)) (IJ (Fin.last k))
      have hA : castPart (by simp : (Fin.snoc h g : Fin (k + 1) → ℕ) (Fin.castSucc i) = h i)
          (IJ (Fin.castSucc i)) = I i :=
        Subtype.ext (snocPart_castSucc_val I J i)
      have hB : castPart (by simp : (Fin.snoc h g : Fin (k + 1) → ℕ) (Fin.last k) = g)
          (IJ (Fin.last k)) = J :=
        Subtype.ext (snocPart_last_val I J)
      change (twoPtFusion e_i _ _ (IJ (Fin.castSucc i)) (IJ (Fin.last k)) E_i : F) = _
      rw [h1, hA, hB]
    by_cases h2n : S_other ≤ 2 * n
    · rw [dif_pos h2n]
      congr 1
      let e_i : ℕ := 2 * n - S_other
      let e₀ : Fin k → Fin (2 * n + 1) := fun j =>
        if hj : j = i then ⟨e_i, by omega⟩
        else ⟨h j, by
          have hle : h j ≤ S_other :=
            Finset.single_le_sum (f := h) (fun _ _ => Nat.zero_le _)
              (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
          omega⟩
      have he₀_sum : ∑ j : Fin k, (e₀ j).1 = 2 * n := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        have h1 : (e₀ i).1 = e_i := by simp [e₀]
        have h2 : ∑ j ∈ Finset.univ.erase i, (e₀ j).1 = S_other := by
          refine Finset.sum_congr rfl fun j hj => ?_
          simp [e₀, Finset.ne_of_mem_erase hj]
        rw [h1, h2]; omega
      rw [Finset.sum_eq_single e₀]
      · rw [if_pos he₀_sum]
        let mkE (E : StrictPart e_i) : ∀ j : Fin k, StrictPart (e₀ j).1 := fun j =>
          if hj : j = i then
            castPart (by subst hj; simp [e₀]) E
          else
            castPart (by simp [e₀, hj]) (I j)
        have hmkE_inj : Function.Injective mkE := by
          intro E₁ E₂ heq
          apply Subtype.ext
          have := congrArg Subtype.val (congrFun heq i)
          simpa [mkE] using this
        have hsum_img :
            (∑ E : ∀ j : Fin k, StrictPart (e₀ j).1,
              pfaffianList (cauchyPairEntry z) (cauchyVerts E) *
                ∏ j : Fin k, I_fusion j (e₀ j).1 (fun a => IJ a.1) (E j)) =
            ∑ E ∈ Finset.univ.image mkE,
              pfaffianList (cauchyPairEntry z) (cauchyVerts E) *
                ∏ j : Fin k, I_fusion j (e₀ j).1 (fun a => IJ a.1) (E j) := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun E _ hE => ?_
          by_contra hnz
          apply hE
          rw [Finset.mem_image]
          have hall_j : ∀ j : Fin k, j ≠ i → (E j).1 = (I j).1 := by
            intro j hji; by_contra hne
            apply hnz
            have h0 : I_fusion j (e₀ j).1 (fun a => IJ a.1) (E j) = 0 := by
              rw [hsing_j j hji, if_neg hne]
            rw [Finset.prod_eq_zero (Finset.mem_univ j) h0, mul_zero]
          refine ⟨castPart (by simp [e₀]) (E i), Finset.mem_univ _, ?_⟩
          funext j
          apply Subtype.ext
          by_cases hj : j = i
          · subst hj; simp [mkE]
          · simp [mkE, hj, (hall_j j hj).symm]
        rw [hsum_img, Finset.sum_image (fun a _ b _ h => hmkE_inj h)]
        refine Finset.sum_congr rfl fun E _ => ?_
        have hverts_eq : cauchyVerts (mkE E) = cauchyVerts (updatePart I i E) := by
          unfold cauchyVerts
          congr 1; funext j; congr 1; congr 1
          by_cases hj : j = i
          · subst hj; simp [mkE, updatePart]
          · simp [mkE, updatePart, hj]
        have hprod_eq : (∏ j : Fin k, I_fusion j (e₀ j).1 (fun a => IJ a.1) (mkE E j)) =
            (twoPtFusion e_i g (h i) (I i) J E : F) := by
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
          have her_one : (∏ j ∈ Finset.univ.erase i,
              I_fusion j (e₀ j).1 (fun a => IJ a.1) (mkE E j)) = 1 := by
            refine Finset.prod_eq_one fun j hj => ?_
            have hji := Finset.ne_of_mem_erase hj
            rw [hsing_j j hji]; simp [mkE, hji]
          rw [her_one, mul_one, hpair_i]
          have hcast_ei : ∀ (a b : ℕ) (hab : a = b) (X : StrictPart a),
              twoPtFusion a g (h i) (I i) J X =
                twoPtFusion b g (h i) (I i) J (castPart hab X) := by
            rintro _ _ rfl X; rfl
          have h1 := hcast_ei (e₀ i).1 e_i (by simp [e₀]) (mkE E i)
          have hE_eq : castPart (by simp [e₀] : (e₀ i).1 = e_i) (mkE E i) = E := by
            apply Subtype.ext; simp [mkE]
          rw [h1, hE_eq]
        rw [hverts_eq, hprod_eq]
      · intro e _ he_ne
        split_ifs with hsum_e
        · refine Finset.sum_eq_zero fun E _ => ?_
          have hex : ∃ j : Fin k, j ≠ i ∧ (e j).1 ≠ h j := by
            by_contra hall
            push Not at hall
            apply he_ne
            funext j
            apply Fin.ext
            by_cases hj : j = i
            · subst hj
              have hrest : ∑ r ∈ Finset.univ.erase j, (e r).1 = S_other :=
                Finset.sum_congr rfl fun r hr => hall r (Finset.ne_of_mem_erase hr)
              rw [← Finset.add_sum_erase _ (fun r => (e r).1) (Finset.mem_univ j), hrest] at hsum_e
              simp [e₀]; omega
            · simp [e₀, hj, hall j hj]
          obtain ⟨j, hji, hne_j⟩ := hex
          have h0 : I_fusion j (e j).1 (fun a => IJ a.1) (E j) = 0 := by
            rw [hsing_j j hji, if_neg]
            intro hset
            have h1 := (E j).2
            have h2 := (I j).2
            rw [hset] at h1
            exact hne_j (h1.symm.trans h2)
          rw [Finset.prod_eq_zero (Finset.mem_univ j) h0, mul_zero]
        · rfl
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [dif_neg h2n]
      have hzero : (∑ e : Fin k → Fin (2 * n + 1),
          if ∑ j : Fin k, (e j).1 = 2 * n then
            ∑ E : ∀ j : Fin k, StrictPart (e j).1,
              pfaffianList (cauchyPairEntry z) (cauchyVerts E) *
                ∏ j : Fin k, I_fusion j (e j).1 (fun a => IJ a.1) (E j)
          else 0) = 0 := by
        refine Finset.sum_eq_zero fun e _ => ?_
        split_ifs with hsum_e
        · refine Finset.sum_eq_zero fun E _ => ?_
          have hex : ∃ j : Fin k, j ≠ i ∧ (e j).1 ≠ h j := by
            by_contra hall
            push Not at hall
            have hrest : ∑ r ∈ Finset.univ.erase i, (e r).1 = S_other :=
              Finset.sum_congr rfl fun r hr => hall r (Finset.ne_of_mem_erase hr)
            rw [← Finset.add_sum_erase _ (fun r => (e r).1) (Finset.mem_univ i), hrest] at hsum_e
            omega
          obtain ⟨j, hji, hne_j⟩ := hex
          have h0 : I_fusion j (e j).1 (fun a => IJ a.1) (E j) = 0 := by
            rw [hsing_j j hji, if_neg]
            intro hset
            have h1 := (E j).2
            have h2 := (I j).2
            rw [hset] at h1
            exact hne_j (h1.symm.trans h2)
          rw [Finset.prod_eq_zero (Finset.mem_univ j) h0, mul_zero]
        · rfl
      rw [hzero, mul_zero]
  -- Polynomial identity linking `P_hg IJ` and `P_fus IJ`
  let Q_hg : Polynomial F := ∏ j : Fin k, (Polynomial.X - Polynomial.C (z j)) ^ ((h j + g) / 2)
  have hQ_sh : Q_hg.comp (Polynomial.C (z i) + Polynomial.X) =
      Polynomial.X ^ ((h i + g) / 2) * R_i := by
    simp only [Q_hg, R_i, Polynomial.prod_comp, Polynomial.pow_comp, Polynomial.sub_comp,
      Polynomial.X_comp, Polynomial.C_comp]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    congr 1
    · simp
    · refine Finset.prod_congr rfl fun j _ => ?_
      congr 1; rw [Polynomial.C_sub]; ring
  have hpoly_id : (P_hg IJ).comp (Polynomial.C (z i) + Polynomial.X) * Q_fus *
      Polynomial.X ^ (H_sum / 2) =
      Q_hg.comp (Polynomial.C (z i) + Polynomial.X) * P_fus IJ := by
    let S_forb : Finset F := Finset.univ.image (fun j : Fin k => z j - z i)
    apply poly_eq_of_eval_eq_cofinite _ _ S_forb
    intro w hw
    have hw_ne : ∀ j : Fin k, z i + w ≠ z j := by
      intro j heq
      apply hw
      exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, by linear_combination -heq⟩
    simp only [Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow]
    have h1 := hP_eval IJ (z i + w) hw_ne
    have h2 := (heval_w w hw_ne).2
    have hQev : Q_hg.eval (z i + w) = ∏ j : Fin k, (z i + w - z j) ^ ((h j + g) / 2) := by
      simp [Q_hg, Polynomial.eval_prod]
    rw [h1, h2, ← hQev]
    ring
  have hPS_id : ((P_hg IJ).comp (Polynomial.C (z i) + Polynomial.X) : PowerSeries F) *
      PowerSeries.X ^ (H_sum / 2 - (h i + g) / 2) = (R_i : PowerSeries F) * S_I := by
    have hd_le : (h i + g) / 2 ≤ H_sum / 2 := by
      have hle : h i ≤ ∑ j : Fin k, h j :=
        Finset.single_le_sum (f := h) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      dsimp only [H_sum]; omega
    have hcoe := congrArg (fun p : Polynomial F => (p : PowerSeries F)) hpoly_id
    simp only [Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X] at hcoe
    rw [hPS_eq, hQ_sh, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X] at hcoe
    have hpow_split : (PowerSeries.X : PowerSeries F) ^ (H_sum / 2) =
        PowerSeries.X ^ ((h i + g) / 2) * PowerSeries.X ^ (H_sum / 2 - (h i + g) / 2) := by
      rw [← pow_add, Nat.add_sub_of_le hd_le]
    have hX_ne : (PowerSeries.X : PowerSeries F) ^ ((h i + g) / 2) ≠ 0 :=
      pow_ne_zero _ PowerSeries.X_ne_zero
    have hQ_ne : (Q_fus : PowerSeries F) ≠ 0 := by
      intro h0
      have h0' : Q_fus = 0 := Polynomial.coe_inj.mp h0
      exact hQ0 (by rw [h0', Polynomial.eval_zero])
    have hmul_eq : (PowerSeries.X ^ ((h i + g) / 2) * (Q_fus : PowerSeries F)) *
        (((P_hg IJ).comp (Polynomial.C (z i) + Polynomial.X) : PowerSeries F) *
          PowerSeries.X ^ (H_sum / 2 - (h i + g) / 2)) =
        (PowerSeries.X ^ ((h i + g) / 2) * (Q_fus : PowerSeries F)) *
          ((R_i : PowerSeries F) * S_I) := by
      calc _ = ((P_hg IJ).comp (Polynomial.C (z i) + Polynomial.X) : PowerSeries F) *
              (Q_fus : PowerSeries F) *
              (PowerSeries.X ^ ((h i + g) / 2) * PowerSeries.X ^ (H_sum / 2 - (h i + g) / 2)) := by ring
        _ = ((P_hg IJ).comp (Polynomial.C (z i) + Polynomial.X) : PowerSeries F) *
              (Q_fus : PowerSeries F) * PowerSeries.X ^ (H_sum / 2) := by rw [← hpow_split]
        _ = PowerSeries.X ^ ((h i + g) / 2) * (R_i : PowerSeries F) *
              ((Q_fus : PowerSeries F) * S_I) := hcoe
        _ = _ := by ring
    exact mul_left_cancel₀ (mul_ne_zero hX_ne hQ_ne) hmul_eq
  have hdeg_fus : (P_fus IJ).natDegree ≤ Q_fus.natDegree + H_sum / 2 := by
    by_cases hP0 : P_fus IJ = 0
    · simp [hP0]
    · have hQhg_monic : Q_hg.Monic :=
        Polynomial.monic_prod_of_monic _ _ fun j _ => (Polynomial.monic_X_sub_C (z j)).pow _
      have hQhg_ne : Q_hg.comp (Polynomial.C (z i) + Polynomial.X) ≠ 0 := by
        intro h0
        have hev : Q_hg.eval (z i) = 0 := by
          have := congrArg (fun p => p.eval 0) h0
          simpa using this
        -- Wait: `Q_hg.eval (z i)` CAN be 0! Use `Monic.ne_zero` + `comp_X` instead!
        have hback : (Q_hg.comp (Polynomial.C (z i) + Polynomial.X)).comp
            (Polynomial.X - Polynomial.C (z i)) = Q_hg := by
          rw [Polynomial.comp_assoc]; simp
        rw [h0, Polynomial.zero_comp] at hback
        exact hQhg_monic.ne_zero hback.symm
      have hLHS_ne : (P_hg IJ).comp (Polynomial.C (z i) + Polynomial.X) * Q_fus *
          Polynomial.X ^ (H_sum / 2) ≠ 0 := by
        rw [hpoly_id]; exact mul_ne_zero hQhg_ne hP0
      have hPhg_ne : P_hg IJ ≠ 0 := by
        intro h0; apply hLHS_ne; simp [h0]
      have hQfus_ne : Q_fus ≠ 0 := fun h0 => hQ0 (by rw [h0, Polynomial.eval_zero])
      have hdeg_eq : ((P_hg IJ).comp (Polynomial.C (z i) + Polynomial.X)).natDegree +
          Q_fus.natDegree + H_sum / 2 =
          (Q_hg.comp (Polynomial.C (z i) + Polynomial.X)).natDegree + (P_fus IJ).natDegree := by
        have hL := congrArg Polynomial.natDegree hpoly_id
        rw [Polynomial.natDegree_mul hQhg_ne hP0] at hL
        rw [Polynomial.natDegree_mul (mul_ne_zero (fun h0 => hLHS_ne (by simp [h0])) hQfus_ne)
          (pow_ne_zero _ Polynomial.X_ne_zero)] at hL
        rw [Polynomial.natDegree_mul (fun h0 => hLHS_ne (by simp [h0])) hQfus_ne] at hL
        rw [Polynomial.natDegree_pow, Polynomial.natDegree_X, mul_one] at hL
        exact hL
      rw [natDegree_comp_C_add_X, natDegree_comp_C_add_X] at hdeg_eq
      have hQhg_deg : Q_hg.natDegree = ∑ j : Fin k, (h j + g) / 2 :=
        natDegree_prod_X_sub_C_pow _ _ _
      have hPhg_le := (hP_deg IJ).resolve_left hPhg_ne
      omega
  exact ⟨heval_w, hPS_eq, hPS_id, hdeg_fus⟩


/-- Helper 4a-i: Flatten `kronPow (l.foldr (kron (T p)) oneObj) n` to a single `piTensorObj`
over `M_tot := n * l.length` factors. -/
private lemma betaLower_kronPow_flat_equiv {F : Type} [Field F] {k : ℕ} {ι : Type}
    (z : Fin k → F) (s : F)
    (h_of : ι → Fin k → ℕ) (g_of : ι → ℕ)
    (T : ι → MME.TensorObj F (k + 1))
    (hTeq : ∀ p : ι, TensorLinEquiv (T p)
      (piTensorObj F (fun site => StrictPart ((Fin.snoc (h_of p) (g_of p) : Fin (k + 1) → ℕ) site))
        (fun I => pfaffianList (cauchyPairEntry (Fin.snoc z s)) (cauchyVerts I))))
    (l : List ι) (n : ℕ) :
    let M_tot := n * l.length
    let idx_flat (ρ : Fin M_tot) : ι := l[(finProdFinEquiv.symm ρ).2.1]
    let m_of (p : ι) : Fin (k + 1) → ℕ := Fin.snoc (h_of p) (g_of p)
    Nonempty (TensorLinEquiv
      (kronPow (l.foldr (fun p acc => MME.TensorObj.kron (T p) acc) MME.TensorObj.oneObj) n)
      (piTensorObj F (fun site => ∀ ρ : Fin M_tot, StrictPart (m_of (idx_flat ρ) site))
        (fun I => ∏ ρ : Fin M_tot,
          pfaffianList (cauchyPairEntry (Fin.snoc z s)) (cauchyVerts (fun site => I site ρ))))) := by
  intro M_tot idx_flat m_of
  have hfold_eq : TensorLinEquiv
      (l.foldr (fun p acc => MME.TensorObj.kron (T p) acc) MME.TensorObj.oneObj)
      (piTensorObj F (fun site => ∀ r : Fin l.length, StrictPart (m_of (l[r.1]) site))
        (fun idx => ∏ r : Fin l.length,
          pfaffianList (cauchyPairEntry (Fin.snoc z s)) (cauchyVerts (fun site => idx site r)))) := by
    have h1 : ∀ (ls : List ι),
        TensorLinEquiv
          (ls.foldr (fun p acc => MME.TensorObj.kron (T p) acc) MME.TensorObj.oneObj)
          (ls.foldr (fun p acc => MME.TensorObj.kron
            (piTensorObj F (fun site => StrictPart (m_of p site))
              (fun I => pfaffianList (cauchyPairEntry (Fin.snoc z s)) (cauchyVerts I))) acc)
            MME.TensorObj.oneObj) := by
      intro ls
      induction ls with
      | nil => exact TensorLinEquiv.refl _
      | cons a rest ih => exact (hTeq a).kron ih
    exact (h1 l).trans (list_foldr_kron_piTensorObj_equiv
      (fun p site => StrictPart (m_of p site))
      (fun p I => pfaffianList (cauchyPairEntry (Fin.snoc z s)) (cauchyVerts I)) l)
  let eFlat : (Fin n × Fin l.length) ≃ Fin M_tot := finProdFinEquiv
  let α_flat (site : Fin (k + 1)) : Type :=
    ∀ ρ : Fin M_tot, StrictPart (m_of (idx_flat ρ) site)
  let c_flat (I : ∀ site : Fin (k + 1), α_flat site) : F :=
    ∏ ρ : Fin M_tot, pfaffianList (cauchyPairEntry (Fin.snoc z s))
      (cauchyVerts (fun site => I site ρ))
  have h1 := (hfold_eq.kronPow n).trans (kronPow_piTensorObj_equiv _ _ n)
  let eSite (site : Fin (k + 1)) :
      (Fin n → ∀ r : Fin l.length, StrictPart (m_of (l[r.1]) site)) ≃ α_flat site :=
    { toFun := fun f ρ => f (eFlat.symm ρ).1 (eFlat.symm ρ).2
      invFun := fun g q r => castPart (by
        dsimp only [idx_flat, eFlat]
        exact congrArg (fun x : Fin l.length => m_of l[x.1] site)
          (congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (q, r)))) (g (eFlat (q, r)))
      left_inv := fun f => by
        funext q r; apply Subtype.ext
        have hinv : eFlat.symm (eFlat (q, r)) = (q, r) := eFlat.symm_apply_apply (q, r)
        have hval : ∀ (p : Fin n × Fin l.length), eFlat.symm (eFlat (q, r)) = p →
            (f (eFlat.symm (eFlat (q, r))).1 (eFlat.symm (eFlat (q, r))).2).1 = (f p.1 p.2).1 := by
          intro p hp; rw [hp]
        exact hval (q, r) hinv
      right_inv := fun g => by
        funext ρ; apply Subtype.ext
        have hinv : eFlat (eFlat.symm ρ) = ρ := eFlat.apply_symm_apply ρ
        have hval : ∀ (ρ' : Fin M_tot), eFlat (eFlat.symm ρ) = ρ' →
            (g (eFlat (eFlat.symm ρ))).1 = (g ρ').1 := by
          intro ρ' hρ; rw [hρ]
        exact hval ρ hinv }
  have hcoef : (fun idx : ∀ site : Fin (k + 1), α_flat site =>
      ∏ q : Fin n, ∏ r : Fin l.length,
        pfaffianList (cauchyPairEntry (Fin.snoc z s))
          (cauchyVerts (fun site => ((eSite site).symm (idx site)) q r))) = c_flat := by
    funext idx
    rw [← Fintype.prod_prod_type']
    refine Fintype.prod_equiv eFlat _ _ fun ⟨q, r⟩ => ?_
    rfl
  have h2 : TensorLinEquiv
      (piTensorObj F (fun s => Fin n → ∀ r : Fin l.length, StrictPart (m_of (l[r.1]) s))
        (fun idx => ∏ q : Fin n, ∏ r : Fin l.length,
          pfaffianList (cauchyPairEntry (Fin.snoc z s)) (cauchyVerts (fun site => idx site q r))))
      (piTensorObj F α_flat c_flat) :=
    hcoef ▸ piTensorObj_reindex
      (fun s => Fin n → ∀ r : Fin l.length, StrictPart (m_of (l[r.1]) s)) α_flat eSite
      (fun idx => ∏ q : Fin n, ∏ r : Fin l.length,
        pfaffianList (cauchyPairEntry (Fin.snoc z s)) (cauchyVerts (fun site => idx site q r)))
  exact ⟨h1.trans h2⟩

/-- Helper 4a: Equivalence between `applyClosure (kronPow (l.foldr (kron (T p)) oneObj) n) ξ`
and a flat `piTensorObj` over `M_tot := n * l.length` factors. -/
private lemma betaLower_flat_closure_equiv {F : Type} [Field F] {k : ℕ} {ι : Type}
    (z : Fin k → F) (s : F)
    (h_of : ι → Fin k → ℕ) (g_of : ι → ℕ)
    (T : ι → MME.TensorObj F (k + 1))
    (hTeq : ∀ p : ι, TensorLinEquiv (T p)
      (piTensorObj F (fun site => StrictPart ((Fin.snoc (h_of p) (g_of p) : Fin (k + 1) → ℕ) site))
        (fun I => pfaffianList (cauchyPairEntry (Fin.snoc z s)) (cauchyVerts I))))
    (l : List ι) (n : ℕ)
    (ξ : ∀ r : Fin 1,
      (kronPow (l.foldr (fun p acc => MME.TensorObj.kron (T p) acc) MME.TensorObj.oneObj) n).V
        (Fin.natAdd k r) →ₗ[F] F) :
    let M_tot := n * l.length
    let idx_flat (ρ : Fin M_tot) : ι := l[(finProdFinEquiv.symm ρ).2.1]
    let h_ρ (ρ : Fin M_tot) : Fin k → ℕ := h_of (idx_flat ρ)
    let g_ρ (ρ : Fin M_tot) : ℕ := g_of (idx_flat ρ)
    let α_k (j : Fin k) : Type := ∀ ρ : Fin M_tot, StrictPart (h_ρ ρ j)
    ∃ w_ξ : (∀ ρ : Fin M_tot, StrictPart (g_ρ ρ)) → F,
      Nonempty (TensorLinEquiv
        (applyClosure
          (kronPow (l.foldr (fun p acc => MME.TensorObj.kron (T p) acc) MME.TensorObj.oneObj) n) ξ)
        (piTensorObj F α_k (fun I =>
          ∑ J : (∀ ρ : Fin M_tot, StrictPart (g_ρ ρ)),
            w_ξ J * ∏ ρ : Fin M_tot,
              pfaffianList (cauchyPairEntry (Fin.snoc z s))
                (cauchyVerts (snocPart (fun j => I j ρ) (J ρ)))))) := by
  intro M_tot idx_flat h_ρ g_ρ α_k
  let m_of (p : ι) : Fin (k + 1) → ℕ := Fin.snoc (h_of p) (g_of p)
  let α_flat (site : Fin (k + 1)) : Type :=
    ∀ ρ : Fin M_tot, StrictPart (m_of (idx_flat ρ) site)
  let c_flat (I : ∀ site : Fin (k + 1), α_flat site) : F :=
    ∏ ρ : Fin M_tot, pfaffianList (cauchyPairEntry (Fin.snoc z s))
      (cauchyVerts (fun site => I site ρ))
  obtain ⟨hXn_eq⟩ := betaLower_kronPow_flat_equiv z s h_of g_of T hTeq l n
  have hcl1 := applyClosure_equiv_of_linEquiv hXn_eq ξ
  let ξ' : ∀ r : Fin 1, (α_flat (Fin.natAdd k r) → F) →ₗ[F] F :=
    fun r => ξ r ∘ₗ (hXn_eq.equiv (Fin.natAdd k r)).symm.toLinearMap
  have hcl2 := applyClosure_piTensorObj_equiv α_flat c_flat ξ'
  let e_k (j : Fin k) : α_flat (Fin.castAdd 1 j) ≃ α_k j :=
    { toFun := fun f ρ => castPart (by
        have hc : Fin.castAdd 1 j = Fin.castSucc j := Fin.ext rfl
        rw [hc]; simp [m_of, h_ρ]) (f ρ)
      invFun := fun f ρ => castPart (by
        have hc : Fin.castAdd 1 j = Fin.castSucc j := Fin.ext rfl
        rw [hc]; simp [m_of, h_ρ]) (f ρ)
      left_inv := fun f => by funext ρ; apply Subtype.ext; rfl
      right_inv := fun f => by funext ρ; apply Subtype.ext; rfl }
  let e_last : (∀ ρ : Fin M_tot, StrictPart (g_ρ ρ)) ≃ α_flat (Fin.natAdd k 0) :=
    { toFun := fun J ρ => castPart (by
        have hl : Fin.natAdd k (0 : Fin 1) = Fin.last k := Fin.ext (by simp)
        rw [hl]; simp [m_of, g_ρ]) (J ρ)
      invFun := fun J ρ => castPart (by
        have hl : Fin.natAdd k (0 : Fin 1) = Fin.last k := Fin.ext (by simp)
        rw [hl]; simp [m_of, g_ρ]) (J ρ)
      left_inv := fun J => by funext ρ; apply Subtype.ext; rfl
      right_inv := fun J => by funext ρ; apply Subtype.ext; rfl }
  let w_ξ (J : ∀ ρ : Fin M_tot, StrictPart (g_ρ ρ)) : F :=
    ξ' 0 (@Pi.single (α_flat (Fin.natAdd k 0)) (fun _ => F) _
      (fun x y => Classical.propDecidable (x = y)) (e_last J) (1 : F))
  refine ⟨w_ξ, ⟨?_⟩⟩
  let aux (c' : (∀ j : Fin k, α_flat (Fin.castAdd 1 j)) → F)
      (hc' : (fun I : ∀ j : Fin k, α_k j => c' (fun j => (e_k j).symm (I j))) =
        (fun I => ∑ J : (∀ ρ : Fin M_tot, StrictPart (g_ρ ρ)),
          w_ξ J * ∏ ρ : Fin M_tot,
            pfaffianList (cauchyPairEntry (Fin.snoc z s))
              (cauchyVerts (snocPart (fun j => I j ρ) (J ρ))))) :
      TensorLinEquiv (piTensorObj F (fun j => α_flat (Fin.castAdd 1 j)) c')
        (piTensorObj F α_k (fun I => ∑ J : (∀ ρ : Fin M_tot, StrictPart (g_ρ ρ)),
          w_ξ J * ∏ ρ : Fin M_tot,
            pfaffianList (cauchyPairEntry (Fin.snoc z s))
              (cauchyVerts (snocPart (fun j => I j ρ) (J ρ))))) :=
    hc' ▸ piTensorObj_reindex (K := F) (fun j => α_flat (Fin.castAdd 1 j)) α_k e_k c'
  refine (hcl1.trans hcl2).trans (aux _ ?_)
  funext I
  rw [← e_last.sum_comp]
  refine Finset.sum_congr rfl fun J _ => ?_
  dsimp only [c_flat, w_ξ]
  congr 1
  refine Finset.prod_congr rfl fun ρ _ => ?_
  congr 1; unfold cauchyVerts
  refine congrArg (fun f : Fin (k + 1) → List (Fin (k + 1) × ℕ) => (List.finRange (k + 1)).flatMap f) (funext fun site => ?_)
  have hset : (Fin.addCases (motive := fun site => α_flat site)
        (fun j => (e_k j).symm (I j))
        (fun r => by have hr : r = 0 := Subsingleton.elim r 0; subst hr; exact e_last J)
        site ρ).1 =
      (snocPart (fun j => I j ρ) (J ρ) site).1 := by
    refine Fin.lastCases ?_ ?_ site
    · have hnat : Fin.last k = Fin.natAdd k (0 : Fin 1) := Fin.ext (by simp)
      rw [snocPart_last_val]
      have h1 : ∀ (s' : Fin (k + 1)) (hs' : s' = Fin.natAdd k (0 : Fin 1)),
          (Fin.addCases (motive := fun site => α_flat site)
            (fun j => (e_k j).symm (I j))
            (fun r => by have hr : r = 0 := Subsingleton.elim r 0; subst hr; exact e_last J)
            s' ρ).1 = (J ρ).1 := by
        intro s' hs'; subst hs'; simp [e_last]
      exact h1 (Fin.last k) hnat
    · intro j
      rw [snocPart_castSucc_val]
      have hcast : Fin.castSucc j = Fin.castAdd 1 j := Fin.ext rfl
      have h1 : ∀ (s' : Fin (k + 1)) (hs' : s' = Fin.castAdd 1 j),
          (Fin.addCases (motive := fun site => α_flat site)
            (fun j => (e_k j).symm (I j))
            (fun r => by have hr : r = 0 := Subsingleton.elim r 0; subst hr; exact e_last J)
            s' ρ).1 = (I j ρ).1 := by
        intro s' hs'; subst hs'; simp [e_k]
      exact h1 (Fin.castSucc j) hcast
  rw [hset]

/-- Helper 4b: Price of `∏_ρ C(h_ρ; z)` packaged as a `piTensorObj`. -/
private lemma price_eval_prod_cauchy {F : Type} [Field F] {k M_tot : ℕ} {hk : 1 < k}
    (H : ScalePrice F k hk) (z : Fin k → F) (h_ρ : Fin M_tot → Fin k → ℕ)
    (hne : (piTensorObj F (fun j => ∀ ρ : Fin M_tot, StrictPart (h_ρ ρ j))
      (fun I => ∏ ρ : Fin M_tot,
        pfaffianList (cauchyPairEntry z) (cauchyVerts (fun j => I j ρ)))).t ≠ 0) :
    (∀ ρ : Fin M_tot, (cauchyTensorObj F z (h_ρ ρ)).t ≠ 0) ∧
    Price.eval (some H)
      (piTensorObj F (fun j => ∀ ρ : Fin M_tot, StrictPart (h_ρ ρ j))
        (fun I => ∏ ρ : Fin M_tot,
          pfaffianList (cauchyPairEntry z) (cauchyVerts (fun j => I j ρ)))) =
      ∑ ρ : Fin M_tot, Price.eval (some H) (cauchyTensorObj F z (h_ρ ρ)) := by
  let α_k (j : Fin k) : Type := ∀ ρ : Fin M_tot, StrictPart (h_ρ ρ j)
  let prod_obj := piTensorObj F α_k
    (fun I => ∏ ρ : Fin M_tot, pfaffianList (cauchyPairEntry z) (cauchyVerts (fun j => I j ρ)))
  have hfactors_ne : ∀ ρ : Fin M_tot, (cauchyTensorObj F z (h_ρ ρ)).t ≠ 0 := by
    obtain ⟨I₀, hI₀⟩ := (piTensorObj_t_ne_zero_iff α_k _).mp hne
    intro ρ
    rw [(cauchyTensorObj_equiv_piTensorObj z (h_ρ ρ)).nonzero_iff, piTensorObj_t_ne_zero_iff]
    refine ⟨fun j => I₀ j ρ, ?_⟩
    intro h0
    exact hI₀ (Finset.prod_eq_zero (Finset.mem_univ ρ) h0)
  refine ⟨hfactors_ne, ?_⟩
  have hlist_eq : TensorLinEquiv
      ((List.finRange M_tot).foldr
        (fun ρ acc => MME.TensorObj.kron (cauchyTensorObj F z (h_ρ ρ)) acc)
        MME.TensorObj.oneObj) prod_obj := by
    have h1 : ∀ (ls : List (Fin M_tot)),
        TensorLinEquiv
          (ls.foldr (fun ρ acc => MME.TensorObj.kron (cauchyTensorObj F z (h_ρ ρ)) acc)
            MME.TensorObj.oneObj)
          (ls.foldr (fun ρ acc => MME.TensorObj.kron
            (piTensorObj F (fun j => StrictPart (h_ρ ρ j))
              (fun I => pfaffianList (cauchyPairEntry z) (cauchyVerts I))) acc)
            MME.TensorObj.oneObj) := by
      intro ls
      induction ls with
      | nil => exact TensorLinEquiv.refl _
      | cons a rest ih => exact (cauchyTensorObj_equiv_piTensorObj z (h_ρ a)).kron ih
    have h2 := (h1 (List.finRange M_tot)).trans
      (list_foldr_kron_piTensorObj_equiv (fun ρ j => StrictPart (h_ρ ρ j))
        (fun ρ I => pfaffianList (cauchyPairEntry z) (cauchyVerts I)) (List.finRange M_tot))
    let e_r : Fin (List.finRange M_tot).length ≃ Fin M_tot := finCongr List.length_finRange
    have hget : ∀ r : Fin (List.finRange M_tot).length, (List.finRange M_tot)[r.1] = e_r r :=
      fun r => by simp [e_r]
    let eSite (j : Fin k) :
        (∀ r : Fin (List.finRange M_tot).length, StrictPart (h_ρ (List.finRange M_tot)[r.1] j)) ≃
        α_k j :=
      { toFun := fun f ρ => castPart (by simp [hget]) (f (e_r.symm ρ))
        invFun := fun f r => castPart (by simp [hget]) (f (e_r r))
        left_inv := fun f => by funext r; apply Subtype.ext; rfl
        right_inv := fun f => by funext ρ; apply Subtype.ext; rfl }
    have hcoef : (fun idx : ∀ j : Fin k, α_k j =>
        ∏ r : Fin (List.finRange M_tot).length,
          pfaffianList (cauchyPairEntry z)
            (cauchyVerts (fun j => ((eSite j).symm (idx j)) r))) =
        (fun I => ∏ ρ : Fin M_tot,
          pfaffianList (cauchyPairEntry z) (cauchyVerts (fun j => I j ρ))) := by
      funext idx
      refine Fintype.prod_equiv e_r _ _ fun r => ?_
      rfl
    have h3 : TensorLinEquiv
        (piTensorObj F (fun j => ∀ r : Fin (List.finRange M_tot).length,
          StrictPart (h_ρ (List.finRange M_tot)[r.1] j))
          (fun idx => ∏ r : Fin (List.finRange M_tot).length,
            pfaffianList (cauchyPairEntry z) (cauchyVerts (fun j => idx j r))))
        (piTensorObj F α_k (fun I => ∏ ρ : Fin M_tot,
          pfaffianList (cauchyPairEntry z) (cauchyVerts (fun j => I j ρ)))) :=
      hcoef ▸ piTensorObj_reindex
        (fun j => ∀ r : Fin (List.finRange M_tot).length,
          StrictPart (h_ρ (List.finRange M_tot)[r.1] j))
        α_k eSite
        (fun idx => ∏ r : Fin (List.finRange M_tot).length,
          pfaffianList (cauchyPairEntry z) (cauchyVerts (fun j => idx j r)))
    exact h2.trans h3
  have heval_list := (list_foldr_kron_eval (some H)
    ((List.finRange M_tot).map (fun ρ => cauchyTensorObj F z (h_ρ ρ)))
    (fun X hX => by rcases List.mem_map.mp hX with ⟨ρ, _, rfl⟩; exact hfactors_ne ρ)).2
  rw [List.foldr_map] at heval_list
  rw [← (price_eval_congr_iso (some H) hlist_eq.toIsomorphic (hlist_eq.nonzero_iff.mpr hne)).2,
    heval_list, List.map_map, ← Fin.sum_univ_def]
  rfl

/-- Helper 4c: Case 1 (`∀ ρ, g_ρ ρ = 0`) of `betaLower_cauchy_prod_le`. -/
private lemma betaLower_case_all_g_zero {F : Type} [Field F] {k M_tot : ℕ} {hk : 1 < k}
    (H : ScalePrice F k hk) (z : Fin k → F) (s : F)
    (h_ρ : Fin M_tot → Fin k → ℕ) (g_ρ : Fin M_tot → ℕ)
    (hall_g0 : ∀ ρ : Fin M_tot, g_ρ ρ = 0)
    (w_ξ : (∀ ρ : Fin M_tot, StrictPart (g_ρ ρ)) → F)
    (hT_ne : (piTensorObj F (fun j => ∀ ρ : Fin M_tot, StrictPart (h_ρ ρ j))
      (fun I => ∑ J : (∀ ρ : Fin M_tot, StrictPart (g_ρ ρ)),
        w_ξ J * ∏ ρ : Fin M_tot,
          pfaffianList (cauchyPairEntry (Fin.snoc z s))
            (cauchyVerts (snocPart (fun j => I j ρ) (J ρ))))).t ≠ 0) :
    (∀ ρ : Fin M_tot, (cauchyTensorObj F z (h_ρ ρ)).t ≠ 0) ∧
    Price.eval (some H)
      (piTensorObj F (fun j => ∀ ρ : Fin M_tot, StrictPart (h_ρ ρ j))
        (fun I => ∑ J : (∀ ρ : Fin M_tot, StrictPart (g_ρ ρ)),
          w_ξ J * ∏ ρ : Fin M_tot,
            pfaffianList (cauchyPairEntry (Fin.snoc z s))
              (cauchyVerts (snocPart (fun j => I j ρ) (J ρ))))) =
      ∑ ρ : Fin M_tot, Price.eval (some H) (cauchyTensorObj F z (h_ρ ρ)) := by
  let α_k (j : Fin k) : Type := ∀ ρ : Fin M_tot, StrictPart (h_ρ ρ j)
  let J₀ : ∀ ρ : Fin M_tot, StrictPart (g_ρ ρ) := fun ρ => ⟨∅, by simp [hall_g0 ρ]⟩
  have huniq_J : ∀ J : (∀ ρ : Fin M_tot, StrictPart (g_ρ ρ)), J = J₀ := by
    intro J; funext ρ; apply Subtype.ext
    by_contra hne
    obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    have hle : 2 * a + 1 ≤ ∑ x ∈ (J ρ).1, (2 * x + 1) :=
      Finset.single_le_sum (f := fun x => 2 * x + 1) (fun _ _ => Nat.zero_le _) ha
    have h0 : ∑ x ∈ (J ρ).1, (2 * x + 1) = g_ρ ρ := (J ρ).2
    have hg0 : g_ρ ρ = 0 := hall_g0 ρ
    omega
  have hpf_map : ∀ (vs : List (Fin k × ℕ)),
      pfaffianList (cauchyPairEntry (Fin.snoc z s))
        (vs.map (fun v => (Fin.castSucc v.1, v.2))) =
      pfaffianList (cauchyPairEntry z) vs := by
    intro vs
    induction hn : vs.length using Nat.strong_induction_on generalizing vs with
    | h n ih =>
      match vs with
      | [] => simp [pfaffianList]
      | [a] => simp [pfaffianList]
      | a :: b :: rest =>
        have hlen : ((b :: rest).map (fun v => (Fin.castSucc v.1, v.2))).length =
            (b :: rest).length := List.length_map _
        have hmap_erase : ∀ (l : List (Fin k × ℕ)) (m : ℕ),
            (l.map (fun v => (Fin.castSucc v.1, v.2))).eraseIdx m =
              (l.eraseIdx m).map (fun v => (Fin.castSucc v.1, v.2)) := by
          intro l; induction l with
          | nil => intro _; rfl
          | cons x xs ih_l => intro m; cases m <;> simp [ih_l]
        simp only [List.map_cons, pfaffianList]
        symm
        refine Fintype.sum_equiv (finCongr hlen).symm _ _ fun t => ?_
        have hget : ((b :: rest).map (fun v => (Fin.castSucc v.1, v.2))).get
            ((finCongr hlen).symm t) =
            (Fin.castSucc ((b :: rest).get t).1, ((b :: rest).get t).2) := by
          simp only [List.get_eq_getElem, List.getElem_map]; rfl
        have herase : ((b :: rest).map (fun v => (Fin.castSucc v.1, v.2))).eraseIdx t.1 =
            ((b :: rest).eraseIdx t.1).map (fun v => (Fin.castSucc v.1, v.2)) :=
          hmap_erase (b :: rest) t.1
        have hpair : cauchyPairEntry (Fin.snoc z s) (Fin.castSucc a.1, a.2)
            (Fin.castSucc ((b :: rest).get t).1, ((b :: rest).get t).2) =
            cauchyPairEntry z a ((b :: rest).get t) := by
          simp [cauchyPairEntry, Fin.castSucc_inj]
        have hlen_lt : ((b :: rest).eraseIdx t.1).length < n := by
          have ht := t.2
          rw [List.length_eraseIdx_of_lt ht]
          simp only [List.length_cons] at ht hn ⊢; omega
        change (-1 : F) ^ t.1 * cauchyPairEntry z a ((b :: rest).get t) *
            pfaffianList (cauchyPairEntry z) ((b :: rest).eraseIdx t.1) =
          (-1 : F) ^ ((finCongr hlen).symm t).1 *
            cauchyPairEntry (Fin.snoc z s) (Fin.castSucc a.1, a.2)
              (((b :: rest).map (fun v => (Fin.castSucc v.1, v.2))).get
                ((finCongr hlen).symm t)) *
            pfaffianList (cauchyPairEntry (Fin.snoc z s))
              (((b :: rest).map (fun v => (Fin.castSucc v.1, v.2))).eraseIdx ((finCongr hlen).symm t).1)
        have hval : ((finCongr hlen).symm t).1 = t.1 := rfl
        rw [hval, hget, hpair, herase, ih _ hlen_lt _ rfl]
  have hc_eq : (fun I : ∀ j : Fin k, α_k j =>
      ∑ J : (∀ ρ : Fin M_tot, StrictPart (g_ρ ρ)),
        w_ξ J * ∏ ρ : Fin M_tot,
          pfaffianList (cauchyPairEntry (Fin.snoc z s))
            (cauchyVerts (snocPart (fun j => I j ρ) (J ρ)))) =
      (fun I => w_ξ J₀ * ∏ ρ : Fin M_tot,
        pfaffianList (cauchyPairEntry z) (cauchyVerts (fun j => I j ρ))) := by
    funext I
    rw [Finset.sum_eq_single J₀ (fun J _ hJ => absurd (huniq_J J) hJ)
      (fun h => absurd (Finset.mem_univ _) h)]
    congr 1
    refine Finset.prod_congr rfl fun ρ _ => ?_
    have hverts : cauchyVerts (snocPart (fun j => I j ρ) (J₀ ρ)) =
        (cauchyVerts (fun j => I j ρ)).map (fun v => (Fin.castSucc v.1, v.2)) := by
      unfold cauchyVerts
      rw [List.finRange_succ_last, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil]
      have hlast_nil : (((snocPart (fun j => I j ρ) (J₀ ρ) (Fin.last k)).1.sort (· ≤ ·)).map
          fun g => (Fin.last k, g)) = [] := by
        rw [snocPart_last_val]; simp [J₀]
      rw [hlast_nil, List.append_nil, List.flatMap_map, List.map_flatMap]
      congr 1; funext j
      rw [snocPart_castSucc_val, List.map_map]; rfl
    rw [hverts, hpf_map]
  have hw_ne : w_ξ J₀ ≠ 0 := by
    intro h0; apply hT_ne
    rw [hc_eq, piTensorObj_t_eq_zero_iff]
    intro I; simp [h0]
  have hsmul : MME.TensorObj.Isomorphic
      (piTensorObj F α_k (fun I => w_ξ J₀ * ∏ ρ : Fin M_tot,
        pfaffianList (cauchyPairEntry z) (cauchyVerts (fun j => I j ρ))))
      (piTensorObj F α_k (fun I => ∏ ρ : Fin M_tot,
        pfaffianList (cauchyPairEntry z) (cauchyVerts (fun j => I j ρ)))) :=
    piTensorObj_smul_iso (by omega : 0 < k) α_k _ hw_ne
  rw [hc_eq] at hT_ne ⊢
  have hprod_ne := restrict_nonzero hsmul.1 hT_ne
  have ⟨hfac, hev⟩ := price_eval_prod_cauchy H z h_ρ hprod_ne
  exact ⟨hfac, (price_eval_congr_iso (some H) hsmul hT_ne).2.trans hev⟩

/-- Helper 4d: Case 2 partial-fraction + cluster-fusion coordinate decomposition. -/
private lemma betaLower_partial_frac_decomp {F : Type} [Field F] [Infinite F]
    {k M_tot R_N : ℕ} (z : Fin k → F) (hz : Function.Injective z)
    (s : F) (hs : ∀ j : Fin k, s ≠ z j)
    (h_ρ : Fin M_tot → Fin k → ℕ) (g_ρ : Fin M_tot → ℕ)
    (hbound : ∀ ρ : Fin M_tot, (∀ j : Fin k, h_ρ ρ j ≤ R_N) ∧ g_ρ ρ ≤ R_N)
    (hH_even : ∀ ρ : Fin M_tot, ((∑ j : Fin k, h_ρ ρ j) + g_ρ ρ) % 2 = 0)
    (ρ₀ : Fin M_tot) (_hρ₀_pos : 0 < g_ρ ρ₀)
    (P_hg : ∀ (ρ : Fin M_tot),
      (∀ site : Fin (k + 1), StrictPart ((Fin.snoc (h_ρ ρ) (g_ρ ρ) : Fin (k + 1) → ℕ) site)) →
      Polynomial F)
    (hP_eval : ∀ ρ I s', (∀ j : Fin k, s' ≠ z j) →
      (P_hg ρ I).eval s' = (∏ j : Fin k, (s' - z j) ^ ((h_ρ ρ j + g_ρ ρ) / 2)) *
        pfaffianList (cauchyPairEntry (Fin.snoc z s')) (cauchyVerts I))
    (hP_deg : ∀ ρ I, P_hg ρ I = 0 ∨ (P_hg ρ I).natDegree ≤ ∑ j : Fin k, (h_ρ ρ j + g_ρ ρ) / 2)
    (hP_lt : ∀ I, P_hg ρ₀ I = 0 ∨ (P_hg ρ₀ I).natDegree < ∑ j : Fin k, (h_ρ ρ₀ j + g_ρ ρ₀) / 2)
    (w_ξ : (∀ ρ : Fin M_tot, StrictPart (g_ρ ρ)) → F) :
    let S_bound := 2 * R_N * M_tot
    let box : Finset (Fin M_tot → Fin (S_bound + 1)) :=
      Finset.univ.filter (fun e' => ∑ ρ : Fin M_tot, (e' ρ).1 ≤ S_bound)
    let S_other (i : Fin k) (ρ : Fin M_tot) := ∑ j ∈ Finset.univ.erase i, h_ρ ρ j
    let d_tot (j : Fin k) := ∑ ρ : Fin M_tot, (h_ρ ρ j + g_ρ ρ) / 2
    let D_tot := ∑ ρ : Fin M_tot, ((∑ j : Fin k, h_ρ ρ j) + g_ρ ρ) / 2
    ∃ ε_f : Fin k → Fin M_tot → ℤ,
      ∀ I : (∀ j : Fin k, ∀ ρ : Fin M_tot, StrictPart (h_ρ ρ j)),
        (∑ J : (∀ ρ : Fin M_tot, StrictPart (g_ρ ρ)),
          w_ξ J * ∏ ρ : Fin M_tot,
            pfaffianList (cauchyPairEntry (Fin.snoc z s))
              (cauchyVerts (snocPart (fun j => I j ρ) (J ρ)))) =
        ∑ ie ∈ (Finset.univ : Finset (Fin k)) ×ˢ box,
          let i := ie.1
          let e' := ie.2
          if ∑ ρ : Fin M_tot, (e' ρ).1 < ∑ ρ : Fin M_tot, (h_ρ ρ i + g_ρ ρ) then
            if ∀ ρ : Fin M_tot, (S_other i ρ + (e' ρ).1) % 2 = 0 then
              let n_sum := ∑ ρ : Fin M_tot, (S_other i ρ + (e' ρ).1) / 2
              if D_tot - d_tot i ≤ n_sum then
                let t := n_sum - (D_tot - d_tot i)
                (s - z i) ^ t / (s - z i) ^ (d_tot i) *
                  ∑ J : (∀ ρ : Fin M_tot, StrictPart (g_ρ ρ)),
                    w_ξ J * ∏ ρ : Fin M_tot,
                      ((ε_f i ρ : F) * ∑ E : StrictPart (e' ρ).1,
                        pfaffianList (cauchyPairEntry z)
                          (cauchyVerts (updatePart (fun j => I j ρ) i E)) *
                          (Classical.choose cauchy_cluster_fusion (e' ρ).1 (g_ρ ρ) (h_ρ ρ i)
                            (I i ρ) (J ρ) E : F))
              else 0
            else 0
          else 0 := by
  intro S_bound box S_other d_tot D_tot
  let H_ρ (ρ : Fin M_tot) : ℕ := (∑ j : Fin k, h_ρ ρ j) + g_ρ ρ
  let twoPt := Classical.choose cauchy_cluster_fusion
  have hfus_all : ∀ (i : Fin k) (ρ : Fin M_tot),
      ∃ (ε_perm : ℤ) (Q_fus : Polynomial F)
        (P_fus : (∀ site : Fin (k + 1), StrictPart ((Fin.snoc (h_ρ ρ) (g_ρ ρ) : Fin (k + 1) → ℕ) site)) →
          Polynomial F),
        (ε_perm = 1 ∨ ε_perm = -1) ∧ Q_fus.eval 0 ≠ 0 ∧
        Q_fus.natDegree ≤ (k + 1) * (k + 1) * (H_ρ ρ / 2) ∧
        (∀ (I_ρ : ∀ j : Fin k, StrictPart (h_ρ ρ j)) (J_ρ : StrictPart (g_ρ ρ)),
          let IJ := snocPart I_ρ J_ρ
          let R_i : Polynomial F :=
            ∏ j ∈ Finset.univ.erase i,
              (Polynomial.C (z i - z j) + Polynomial.X) ^ ((h_ρ ρ j + g_ρ ρ) / 2)
          let S_I : PowerSeries F := PowerSeries.mk (fun m : ℕ =>
            if h2m : S_other i ρ ≤ 2 * m then
              let e_i := 2 * m - S_other i ρ
              (ε_perm : F) * ∑ E : StrictPart e_i,
                pfaffianList (cauchyPairEntry z) (cauchyVerts (updatePart I_ρ i E)) *
                  (twoPt e_i (g_ρ ρ) (h_ρ ρ i) (I_ρ i) J_ρ E : F)
            else 0)
          (∀ w : F, (∀ j : Fin k, z i + w ≠ z j) →
            Q_fus.eval w ≠ 0 ∧
            (P_fus IJ).eval w = Q_fus.eval w * w ^ (H_ρ ρ / 2) *
              pfaffianList (cauchyPairEntry (Fin.snoc z (z i + w))) (cauchyVerts IJ)) ∧
          (P_fus IJ : PowerSeries F) = (Q_fus : PowerSeries F) * S_I ∧
          ((P_hg ρ IJ).comp (Polynomial.C (z i) + Polynomial.X) : PowerSeries F) *
              PowerSeries.X ^ (H_ρ ρ / 2 - (h_ρ ρ i + g_ρ ρ) / 2) =
            (R_i : PowerSeries F) * S_I ∧
          (P_fus IJ).natDegree ≤ Q_fus.natDegree + H_ρ ρ / 2) :=
    fun i ρ => cauchy_single_fusion z hz i (h_ρ ρ) (g_ρ ρ) (P_hg ρ) (hP_eval ρ) (hP_deg ρ)
  let ε_f (i : Fin k) (ρ : Fin M_tot) : ℤ := Classical.choose (hfus_all i ρ)
  have hfus_ps : ∀ (i : Fin k) (ρ : Fin M_tot)
      (I_ρ : ∀ j : Fin k, StrictPart (h_ρ ρ j)) (J_ρ : StrictPart (g_ρ ρ)),
      let R_i : Polynomial F :=
        ∏ j ∈ Finset.univ.erase i,
          (Polynomial.C (z i - z j) + Polynomial.X) ^ ((h_ρ ρ j + g_ρ ρ) / 2)
      let S_I : PowerSeries F := PowerSeries.mk (fun m : ℕ =>
        if h2m : S_other i ρ ≤ 2 * m then
          let e_i := 2 * m - S_other i ρ
          (ε_f i ρ : F) * ∑ E : StrictPart e_i,
            pfaffianList (cauchyPairEntry z) (cauchyVerts (updatePart I_ρ i E)) *
              (twoPt e_i (g_ρ ρ) (h_ρ ρ i) (I_ρ i) J_ρ E : F)
        else 0)
      ((P_hg ρ (snocPart I_ρ J_ρ)).comp (Polynomial.C (z i) + Polynomial.X) : PowerSeries F) *
          PowerSeries.X ^ (H_ρ ρ / 2 - (h_ρ ρ i + g_ρ ρ) / 2) =
        (R_i : PowerSeries F) * S_I := fun i ρ I_ρ J_ρ =>
    ((Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hfus_all i ρ)))).2.2.2
      I_ρ J_ρ).2.2.1
  refine ⟨ε_f, fun I => ?_⟩
  let S_fus (i : Fin k) (ρ : Fin M_tot) (J_ρ : StrictPart (g_ρ ρ)) : PowerSeries F :=
    PowerSeries.mk (fun m : ℕ =>
      if h2m : S_other i ρ ≤ 2 * m then
        let e_i := 2 * m - S_other i ρ
        (ε_f i ρ : F) * ∑ E : StrictPart e_i,
          pfaffianList (cauchyPairEntry z) (cauchyVerts (updatePart (fun j => I j ρ) i E)) *
            (twoPt e_i (g_ρ ρ) (h_ρ ρ i) (I i ρ) J_ρ E : F)
      else 0)
  let P_tot : Polynomial F :=
    ∑ J : (∀ ρ : Fin M_tot, StrictPart (g_ρ ρ)),
      Polynomial.C (w_ξ J) * ∏ ρ : Fin M_tot, P_hg ρ (snocPart (fun j => I j ρ) (J ρ))
  have hPtot_eval : P_tot.eval s / (∏ j : Fin k, (s - z j) ^ (d_tot j)) =
      ∑ J : (∀ ρ : Fin M_tot, StrictPart (g_ρ ρ)),
        w_ξ J * ∏ ρ : Fin M_tot,
          pfaffianList (cauchyPairEntry (Fin.snoc z s))
            (cauchyVerts (snocPart (fun j => I j ρ) (J ρ))) := by
    simp only [P_tot, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_prod]
    have hprod_eval : ∀ J : (∀ ρ : Fin M_tot, StrictPart (g_ρ ρ)),
        (∏ ρ : Fin M_tot, (P_hg ρ (snocPart (fun j => I j ρ) (J ρ))).eval s) =
        (∏ j : Fin k, (s - z j) ^ (d_tot j)) *
          ∏ ρ : Fin M_tot, pfaffianList (cauchyPairEntry (Fin.snoc z s))
            (cauchyVerts (snocPart (fun j => I j ρ) (J ρ))) := by
      intro J
      calc ∏ ρ : Fin M_tot, (P_hg ρ (snocPart (fun j => I j ρ) (J ρ))).eval s
          = ∏ ρ : Fin M_tot, ((∏ j : Fin k, (s - z j) ^ ((h_ρ ρ j + g_ρ ρ) / 2)) *
              pfaffianList (cauchyPairEntry (Fin.snoc z s))
                (cauchyVerts (snocPart (fun j => I j ρ) (J ρ)))) :=
            Finset.prod_congr rfl fun ρ _ => hP_eval ρ _ s hs
        _ = (∏ ρ : Fin M_tot, ∏ j : Fin k, (s - z j) ^ ((h_ρ ρ j + g_ρ ρ) / 2)) *
              ∏ ρ : Fin M_tot, pfaffianList (cauchyPairEntry (Fin.snoc z s))
                (cauchyVerts (snocPart (fun j => I j ρ) (J ρ))) := Finset.prod_mul_distrib
        _ = (∏ j : Fin k, (s - z j) ^ (d_tot j)) * _ := by
            congr 1; rw [Finset.prod_comm]
            exact Finset.prod_congr rfl fun j _ => Finset.prod_pow_eq_pow_sum _ _ _
    have hnum : (∑ J : (∀ ρ : Fin M_tot, StrictPart (g_ρ ρ)),
        w_ξ J * ∏ ρ : Fin M_tot, (P_hg ρ (snocPart (fun j => I j ρ) (J ρ))).eval s) =
        (∏ j : Fin k, (s - z j) ^ (d_tot j)) *
          ∑ J : (∀ ρ : Fin M_tot, StrictPart (g_ρ ρ)),
            w_ξ J * ∏ ρ : Fin M_tot,
              pfaffianList (cauchyPairEntry (Fin.snoc z s))
                (cauchyVerts (snocPart (fun j => I j ρ) (J ρ))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun J _ => ?_
      rw [hprod_eval J]; ring
    rw [hnum]
    have hQne : (∏ j : Fin k, (s - z j) ^ (d_tot j)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (sub_ne_zero.mpr (hs j))
    exact mul_div_cancel_left₀ _ hQne
  have hPtot_deg : P_tot = 0 ∨
      P_tot.natDegree < (∏ j : Fin k, (Polynomial.X - Polynomial.C (z j)) ^ (d_tot j)).natDegree := by
    have hQdeg : (∏ j : Fin k, (Polynomial.X - Polynomial.C (z j)) ^ (d_tot j)).natDegree =
        ∑ j : Fin k, d_tot j := natDegree_prod_X_sub_C_pow _ _ _
    have hterm_lt : ∀ J : (∀ ρ : Fin M_tot, StrictPart (g_ρ ρ)),
        let term := Polynomial.C (w_ξ J) *
          ∏ ρ : Fin M_tot, P_hg ρ (snocPart (fun j => I j ρ) (J ρ))
        term = 0 ∨ term.natDegree < ∑ j : Fin k, d_tot j := by
      intro J term
      by_cases h0 : term = 0
      · exact Or.inl h0
      · right
        have hPne : ∀ ρ : Fin M_tot, P_hg ρ (snocPart (fun j => I j ρ) (J ρ)) ≠ 0 := by
          intro ρ hρ0; apply h0; dsimp only [term]
          rw [Finset.prod_eq_zero (Finset.mem_univ ρ) hρ0, mul_zero]
        have hle1 : term.natDegree ≤
            (∏ ρ : Fin M_tot, P_hg ρ (snocPart (fun j => I j ρ) (J ρ))).natDegree := by
          calc term.natDegree
              ≤ (Polynomial.C (w_ξ J)).natDegree +
                  (∏ ρ : Fin M_tot, P_hg ρ (snocPart (fun j => I j ρ) (J ρ))).natDegree :=
                Polynomial.natDegree_mul_le
            _ = _ := by simp
        have hle2 : (∏ ρ : Fin M_tot, P_hg ρ (snocPart (fun j => I j ρ) (J ρ))).natDegree ≤
            ∑ ρ : Fin M_tot, (P_hg ρ (snocPart (fun j => I j ρ) (J ρ))).natDegree :=
          Polynomial.natDegree_prod_le _ _
        have hlt_sum : ∑ ρ : Fin M_tot, (P_hg ρ (snocPart (fun j => I j ρ) (J ρ))).natDegree <
            ∑ ρ : Fin M_tot, ∑ j : Fin k, (h_ρ ρ j + g_ρ ρ) / 2 :=
          Finset.sum_lt_sum (fun ρ _ => (hP_deg ρ _).resolve_left (hPne ρ))
            ⟨ρ₀, Finset.mem_univ ρ₀, (hP_lt _).resolve_left (hPne ρ₀)⟩
        have hswap : (∑ ρ : Fin M_tot, ∑ j : Fin k, (h_ρ ρ j + g_ρ ρ) / 2) =
            ∑ j : Fin k, d_tot j := Finset.sum_comm
        omega
    by_cases h0 : P_tot = 0
    · exact Or.inl h0
    · right; rw [hQdeg]
      have hpos : 0 < ∑ j : Fin k, d_tot j := by
        by_contra hnp
        have hz0 : ∑ j : Fin k, d_tot j = 0 := by omega
        apply h0
        exact Finset.sum_eq_zero fun J _ => (hterm_lt J).resolve_right (by omega)
      have hle : P_tot.natDegree ≤ (∑ j : Fin k, d_tot j) - 1 :=
        Polynomial.natDegree_sum_le_of_forall_le Finset.univ
          (fun J => Polynomial.C (w_ξ J) *
            ∏ ρ : Fin M_tot, P_hg ρ (snocPart (fun j => I j ρ) (J ρ)))
          (n := (∑ j : Fin k, d_tot j) - 1) fun J _ => by
            rcases hterm_lt J with hJ0 | hJlt
            · simp [hJ0]
            · omega
      omega
  let S_tot (i : Fin k) : PowerSeries F :=
    ∑ J : (∀ ρ : Fin M_tot, StrictPart (g_ρ ρ)),
      PowerSeries.C (w_ξ J) * ∏ ρ : Fin M_tot, S_fus i ρ (J ρ)
  have hdi_le_D : ∀ i : Fin k, d_tot i ≤ D_tot := fun i =>
    Finset.sum_le_sum fun ρ _ => by
      have hle : h_ρ ρ i ≤ ∑ j : Fin k, h_ρ ρ j :=
        Finset.single_le_sum (f := h_ρ ρ) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
  have hPS_tot : ∀ i : Fin k,
      let R_tot : Polynomial F :=
        ∏ j ∈ Finset.univ.erase i, (Polynomial.C (z i - z j) + Polynomial.X) ^ (d_tot j)
      ((P_tot.comp (Polynomial.C (z i) + Polynomial.X) : Polynomial F) : PowerSeries F) *
          PowerSeries.X ^ (D_tot - d_tot i) =
        (R_tot : PowerSeries F) * S_tot i := by
    intro i R_tot
    have hcoe_prod : ∀ {α : Type} (s' : Finset α) (f' : α → Polynomial F),
        ((∏ a ∈ s', f' a : Polynomial F) : PowerSeries F) = ∏ a ∈ s', (f' a : PowerSeries F) := by
      intro α s' f'
      induction s' using Finset.induction_on with
      | empty => simp
      | insert a s' ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, Polynomial.coe_mul, ih]
    have hcoe_sum : ∀ {α : Type} (s' : Finset α) (f' : α → Polynomial F),
        ((∑ a ∈ s', f' a : Polynomial F) : PowerSeries F) = ∑ a ∈ s', (f' a : PowerSeries F) := by
      intro α s' f'
      induction s' using Finset.induction_on with
      | empty => simp
      | insert a s' ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coe_add, ih]
    have hR_prod : (R_tot : PowerSeries F) =
        ∏ ρ : Fin M_tot,
          ((∏ j ∈ Finset.univ.erase i,
            (Polynomial.C (z i - z j) + Polynomial.X) ^ ((h_ρ ρ j + g_ρ ρ) / 2) :
            Polynomial F) : PowerSeries F) := by
      rw [← hcoe_prod]; congr 1; dsimp only [R_tot]; rw [Finset.prod_comm]
      exact Finset.prod_congr rfl fun j _ => (Finset.prod_pow_eq_pow_sum _ _ _).symm
    have hX_prod : (PowerSeries.X : PowerSeries F) ^ (D_tot - d_tot i) =
        ∏ ρ : Fin M_tot, PowerSeries.X ^ (H_ρ ρ / 2 - (h_ρ ρ i + g_ρ ρ) / 2) := by
      rw [Finset.prod_pow_eq_pow_sum]; congr 1
      have hsub : ∀ ρ : Fin M_tot, (h_ρ ρ i + g_ρ ρ) / 2 ≤ H_ρ ρ / 2 := fun ρ => by
        have hle : h_ρ ρ i ≤ ∑ j : Fin k, h_ρ ρ j :=
          Finset.single_le_sum (f := h_ρ ρ) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        dsimp only [H_ρ]; omega
      have hadd : (∑ ρ : Fin M_tot, (H_ρ ρ / 2 - (h_ρ ρ i + g_ρ ρ) / 2)) + d_tot i = D_tot := by
        dsimp only [d_tot, D_tot]; rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun ρ _ => Nat.sub_add_cancel (hsub ρ)
      omega
    have hPsh : P_tot.comp (Polynomial.C (z i) + Polynomial.X) =
        ∑ J : (∀ ρ : Fin M_tot, StrictPart (g_ρ ρ)),
          Polynomial.C (w_ξ J) *
            ∏ ρ : Fin M_tot,
              (P_hg ρ (snocPart (fun j => I j ρ) (J ρ))).comp
                (Polynomial.C (z i) + Polynomial.X) := by
      simp [P_tot, Polynomial.sum_comp, Polynomial.mul_comp, Polynomial.prod_comp]
    rw [hPsh, hcoe_sum, Finset.sum_mul, hR_prod, Finset.mul_sum]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [Polynomial.coe_mul, Polynomial.coe_C, hcoe_prod, mul_assoc, hX_prod,
      ← Finset.prod_mul_distrib, mul_left_comm, ← Finset.prod_mul_distrib]
    congr 1
    exact Finset.prod_congr rfl fun ρ _ => hfus_ps i ρ (fun j => I j ρ) (J ρ)
  let a_pf (i : Fin k) (t : ℕ) : F := PowerSeries.coeff (D_tot - d_tot i + t) (S_tot i)
  have ha_pf : ∀ i : Fin k,
      let R_tot : Polynomial F :=
        ∏ j ∈ Finset.univ.erase i, (Polynomial.C (z i - z j) + Polynomial.X) ^ (d_tot j)
      ∀ m : ℕ, m < d_tot i →
        (P_tot.comp (Polynomial.C (z i) + Polynomial.X)).coeff m =
          PowerSeries.coeff m ((R_tot : PowerSeries F) *
            PowerSeries.mk (fun t => if t < d_tot i then a_pf i t else 0)) := by
    intro i R_tot m hm
    have hR0 : R_tot.eval 0 ≠ 0 := by
      simp only [R_tot, Polynomial.eval_prod, Polynomial.eval_pow, Polynomial.eval_add,
        Polynomial.eval_C, Polynomial.eval_X, add_zero]
      exact Finset.prod_ne_zero_iff.mpr fun j hj =>
        pow_ne_zero _ (sub_ne_zero.mpr (fun h => (Finset.ne_of_mem_erase hj) (hz h.symm)))
    obtain ⟨uR, huR⟩ : IsUnit (R_tot : PowerSeries F) := by
      rw [PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero]
      simpa [Polynomial.coeff_zero_eq_eval_zero] using hR0
    have hS_factor : S_tot i =
        PowerSeries.X ^ (D_tot - d_tot i) * PowerSeries.mk (fun t => a_pf i t) := by
      have hlow : ∀ r < D_tot - d_tot i, PowerSeries.coeff r (S_tot i) = 0 := by
        intro r hr
        have huR_inv : ((uR⁻¹ : (PowerSeries F)ˣ) : PowerSeries F) * (R_tot : PowerSeries F) = 1 := by
          rw [← huR]; exact_mod_cast uR.inv_mul
        have hmul : S_tot i = ((uR⁻¹ : (PowerSeries F)ˣ) : PowerSeries F) *
            ((P_tot.comp (Polynomial.C (z i) + Polynomial.X) : PowerSeries F) *
              PowerSeries.X ^ (D_tot - d_tot i)) := by
          rw [hPS_tot i, ← mul_assoc, huR_inv, one_mul]
        rw [hmul, ← mul_assoc, PowerSeries.coeff_mul_X_pow']
        exact if_neg (not_le.mpr hr)
      ext r
      rw [PowerSeries.coeff_X_pow_mul']
      split_ifs with hge
      · simp [a_pf, Nat.add_sub_of_le hge]
      · exact hlow r (not_le.mp hge)
    have hcancel : ((P_tot.comp (Polynomial.C (z i) + Polynomial.X) : Polynomial F) : PowerSeries F) =
        (R_tot : PowerSeries F) * PowerSeries.mk (fun t => a_pf i t) := by
      have h1 := hPS_tot i
      rw [hS_factor] at h1
      have h2 : PowerSeries.X ^ (D_tot - d_tot i) *
            ((P_tot.comp (Polynomial.C (z i) + Polynomial.X) : Polynomial F) : PowerSeries F) =
          PowerSeries.X ^ (D_tot - d_tot i) *
            ((R_tot : PowerSeries F) * PowerSeries.mk (fun t => a_pf i t)) := by
        calc _ = ((P_tot.comp (Polynomial.C (z i) + Polynomial.X) : Polynomial F) : PowerSeries F) *
              PowerSeries.X ^ (D_tot - d_tot i) := mul_comm _ _
          _ = (R_tot : PowerSeries F) *
              (PowerSeries.X ^ (D_tot - d_tot i) * PowerSeries.mk (fun t => a_pf i t)) := h1
          _ = _ := by ring
      exact mul_left_cancel₀ (pow_ne_zero _ PowerSeries.X_ne_zero) h2
    rw [← Polynomial.coeff_coe, hcancel, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun pq hpq => ?_
    have hq : pq.2 < d_tot i := by have := Finset.mem_antidiagonal.mp hpq; omega
    simp [PowerSeries.coeff_mk, hq]
  rw [← hPtot_eval, partial_fraction_eval z hz d_tot P_tot hPtot_deg a_pf ha_pf s hs,
    Finset.sum_product]
  refine Finset.sum_congr rfl fun i _ => ?_
  -- Expand each `a_pf i t` over `e' ∈ box` and swap `t` and `e'`
  have hH_split : ∀ ρ : Fin M_tot, S_other i ρ + (h_ρ ρ i + g_ρ ρ) = H_ρ ρ := fun ρ => by
    dsimp only [S_other, H_ρ]
    rw [← Finset.add_sum_erase _ (h_ρ ρ) (Finset.mem_univ i)]; omega
  have h2D : 2 * D_tot = ∑ ρ : Fin M_tot, H_ρ ρ := by
    dsimp only [D_tot, H_ρ]; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun ρ _ => by have := hH_even ρ; omega
  have h2d_le : 2 * d_tot i ≤ ∑ ρ : Fin M_tot, (h_ρ ρ i + g_ρ ρ) := by
    dsimp only [d_tot]; rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun ρ _ => by omega
  have hsum_H : (∑ ρ : Fin M_tot, S_other i ρ) + (∑ ρ : Fin M_tot, (h_ρ ρ i + g_ρ ρ)) =
      2 * D_tot := by
    rw [h2D, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun ρ _ => hH_split ρ
  have ha_expand : ∀ t : ℕ, t < d_tot i →
      a_pf i t = ∑ e' ∈ box,
        if ∑ ρ : Fin M_tot, (e' ρ).1 =
            (∑ ρ : Fin M_tot, (h_ρ ρ i + g_ρ ρ)) - 2 * (d_tot i - t) then
          if ∀ ρ : Fin M_tot, (S_other i ρ + (e' ρ).1) % 2 = 0 then
            ∑ J : (∀ ρ : Fin M_tot, StrictPart (g_ρ ρ)),
              w_ξ J * ∏ ρ : Fin M_tot,
                ((ε_f i ρ : F) * ∑ E : StrictPart (e' ρ).1,
                  pfaffianList (cauchyPairEntry z)
                    (cauchyVerts (updatePart (fun j => I j ρ) i E)) *
                    (twoPt (e' ρ).1 (g_ρ ρ) (h_ρ ρ i) (I i ρ) (J ρ) E : F))
          else 0
        else 0 := by
    intro t ht
    let N_t : ℕ := D_tot - d_tot i + t
    dsimp only [a_pf, S_tot]
    rw [map_sum]
    have hJ_exp : ∀ J : (∀ ρ : Fin M_tot, StrictPart (g_ρ ρ)),
        PowerSeries.coeff (D_tot - d_tot i + t)
          (PowerSeries.C (w_ξ J) * ∏ ρ : Fin M_tot, S_fus i ρ (J ρ)) =
        w_ξ J * ∑ n : Fin M_tot → Fin (N_t + 1),
          if ∑ ρ : Fin M_tot, (n ρ).1 = N_t then
            ∏ ρ : Fin M_tot, PowerSeries.coeff (n ρ).1 (S_fus i ρ (J ρ))
          else 0 := fun J => by
      change PowerSeries.coeff N_t _ = _
      rw [PowerSeries.coeff_C_mul, powerSeries_coeff_finset_prod]
    have hLHS1 : (∑ J : (∀ ρ : Fin M_tot, StrictPart (g_ρ ρ)),
        PowerSeries.coeff (D_tot - d_tot i + t)
          (PowerSeries.C (w_ξ J) * ∏ ρ : Fin M_tot, S_fus i ρ (J ρ))) =
        ∑ J : (∀ ρ : Fin M_tot, StrictPart (g_ρ ρ)),
          ∑ n : Fin M_tot → Fin (N_t + 1),
            w_ξ J * if ∑ ρ : Fin M_tot, (n ρ).1 = N_t then
              ∏ ρ : Fin M_tot, PowerSeries.coeff (n ρ).1 (S_fus i ρ (J ρ))
            else 0 :=
      Finset.sum_congr rfl fun J _ => by rw [hJ_exp J, Finset.mul_sum]
    rw [hLHS1, Finset.sum_comm]
    have h2Nt_eq : 2 * N_t = (∑ ρ : Fin M_tot, S_other i ρ) +
        ((∑ ρ : Fin M_tot, (h_ρ ρ i + g_ρ ρ)) - 2 * (d_tot i - t)) := by
      have hd_le := hdi_le_D i; dsimp only [N_t]; omega
    have htarget_le_S : (∑ ρ : Fin M_tot, (h_ρ ρ i + g_ρ ρ)) - 2 * (d_tot i - t) ≤ S_bound := by
      have hle : ∑ ρ : Fin M_tot, (h_ρ ρ i + g_ρ ρ) ≤ S_bound := by
        calc ∑ ρ : Fin M_tot, (h_ρ ρ i + g_ρ ρ)
            ≤ ∑ _ρ : Fin M_tot, (2 * R_N) := Finset.sum_le_sum fun ρ _ => by
              have h1 := (hbound ρ).1 i; have h2 := (hbound ρ).2; omega
          _ = M_tot * (2 * R_N) := by simp
          _ = S_bound := by dsimp only [S_bound]; ring
      omega
    let validN := Finset.univ.filter (fun n : Fin M_tot → Fin (N_t + 1) =>
      ∑ ρ : Fin M_tot, (n ρ).1 = N_t ∧ ∀ ρ : Fin M_tot, S_other i ρ ≤ 2 * (n ρ).1)
    let validE := box.filter (fun e' =>
      ∑ ρ : Fin M_tot, (e' ρ).1 =
        (∑ ρ : Fin M_tot, (h_ρ ρ i + g_ρ ρ)) - 2 * (d_tot i - t) ∧
      ∀ ρ : Fin M_tot, (S_other i ρ + (e' ρ).1) % 2 = 0)
    have hLHS_filt :
        (∑ n : Fin M_tot → Fin (N_t + 1), ∑ J : (∀ ρ : Fin M_tot, StrictPart (g_ρ ρ)),
          w_ξ J * if ∑ ρ : Fin M_tot, (n ρ).1 = N_t then
            ∏ ρ : Fin M_tot, PowerSeries.coeff (n ρ).1 (S_fus i ρ (J ρ))
          else 0) =
        ∑ n ∈ validN, ∑ J : (∀ ρ : Fin M_tot, StrictPart (g_ρ ρ)),
          w_ξ J * ∏ ρ : Fin M_tot,
            ((ε_f i ρ : F) * ∑ E : StrictPart (2 * (n ρ).1 - S_other i ρ),
              pfaffianList (cauchyPairEntry z)
                (cauchyVerts (updatePart (fun j => I j ρ) i E)) *
                (twoPt (2 * (n ρ).1 - S_other i ρ) (g_ρ ρ) (h_ρ ρ i) (I i ρ) (J ρ) E : F)) := by
      rw [← Finset.sum_subset (Finset.subset_univ validN)]
      · refine Finset.sum_congr rfl fun n hn => ?_
        have ⟨hsum_n, hge_n⟩ := (Finset.mem_filter.mp hn).2
        refine Finset.sum_congr rfl fun J _ => ?_
        rw [if_pos hsum_n]; congr 1
        exact Finset.prod_congr rfl fun ρ _ => by simp only [S_fus, PowerSeries.coeff_mk, dif_pos (hge_n ρ)]
      · intro n _ hn
        refine Finset.sum_eq_zero fun J _ => ?_
        by_cases hsum_n : ∑ ρ : Fin M_tot, (n ρ).1 = N_t
        · rw [if_pos hsum_n]
          have hex : ∃ ρ : Fin M_tot, ¬ S_other i ρ ≤ 2 * (n ρ).1 := by
            by_contra hall; push Not at hall
            exact hn (Finset.mem_filter.mpr ⟨Finset.mem_univ n, hsum_n, hall⟩)
          obtain ⟨ρ, hρ⟩ := hex
          rw [Finset.prod_eq_zero (Finset.mem_univ ρ) (by simp [S_fus, PowerSeries.coeff_mk, hρ]),
            mul_zero]
        · rw [if_neg hsum_n, mul_zero]
    have hRHS_filt :
        (∑ e' ∈ box,
          if ∑ ρ : Fin M_tot, (e' ρ).1 =
              (∑ ρ : Fin M_tot, (h_ρ ρ i + g_ρ ρ)) - 2 * (d_tot i - t) then
            if ∀ ρ : Fin M_tot, (S_other i ρ + (e' ρ).1) % 2 = 0 then
              ∑ J : (∀ ρ : Fin M_tot, StrictPart (g_ρ ρ)),
                w_ξ J * ∏ ρ : Fin M_tot,
                  ((ε_f i ρ : F) * ∑ E : StrictPart (e' ρ).1,
                    pfaffianList (cauchyPairEntry z)
                      (cauchyVerts (updatePart (fun j => I j ρ) i E)) *
                      (twoPt (e' ρ).1 (g_ρ ρ) (h_ρ ρ i) (I i ρ) (J ρ) E : F))
            else 0
          else 0) =
        ∑ e' ∈ validE, ∑ J : (∀ ρ : Fin M_tot, StrictPart (g_ρ ρ)),
          w_ξ J * ∏ ρ : Fin M_tot,
            ((ε_f i ρ : F) * ∑ E : StrictPart (e' ρ).1,
              pfaffianList (cauchyPairEntry z)
                (cauchyVerts (updatePart (fun j => I j ρ) i E)) *
                (twoPt (e' ρ).1 (g_ρ ρ) (h_ρ ρ i) (I i ρ) (J ρ) E : F)) := by
      have hsubE : validE ⊆ box := Finset.filter_subset _ box
      rw [← Finset.sum_subset hsubE]
      · refine Finset.sum_congr rfl fun e' he' => ?_
        have ⟨h1, h2⟩ := (Finset.mem_filter.mp he').2
        rw [if_pos h1, if_pos h2]
      · intro e' he' hnot
        by_cases h1 : ∑ ρ : Fin M_tot, (e' ρ).1 =
            (∑ ρ : Fin M_tot, (h_ρ ρ i + g_ρ ρ)) - 2 * (d_tot i - t)
        · by_cases h2 : ∀ ρ : Fin M_tot, (S_other i ρ + (e' ρ).1) % 2 = 0
          · exact absurd (Finset.mem_filter.mpr ⟨he', h1, h2⟩) hnot
          · rw [if_pos h1, if_neg h2]
        · rw [if_neg h1]
    rw [hLHS_filt, hRHS_filt]
    refine Finset.sum_bij (fun n hn =>
        fun ρ => ⟨2 * (n ρ).1 - S_other i ρ, by
          have ⟨hsum_n, hge_n⟩ := (Finset.mem_filter.mp hn).2
          have hsum_sub : ∑ r : Fin M_tot, (2 * (n r).1 - S_other i r) =
              (∑ r : Fin M_tot, (h_ρ r i + g_ρ r)) - 2 * (d_tot i - t) := by
            have hadd : (∑ r : Fin M_tot, (2 * (n r).1 - S_other i r)) +
                ∑ r : Fin M_tot, S_other i r = 2 * N_t := by
              rw [← Finset.sum_add_distrib]
              calc ∑ r : Fin M_tot, ((2 * (n r).1 - S_other i r) + S_other i r)
                  = ∑ r : Fin M_tot, 2 * (n r).1 :=
                    Finset.sum_congr rfl fun r _ => Nat.sub_add_cancel (hge_n r)
                _ = 2 * ∑ r : Fin M_tot, (n r).1 := (Finset.mul_sum _ _ _).symm
                _ = 2 * N_t := by rw [hsum_n]
            omega
          have hle : 2 * (n ρ).1 - S_other i ρ ≤ ∑ r : Fin M_tot, (2 * (n r).1 - S_other i r) :=
            Finset.single_le_sum (f := fun r => 2 * (n r).1 - S_other i r)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ ρ)
          omega⟩) ?_ ?_ ?_ ?_
    · intro n hn
      have ⟨hsum_n, hge_n⟩ := (Finset.mem_filter.mp hn).2
      have hsum_sub : ∑ r : Fin M_tot, (2 * (n r).1 - S_other i r) =
          (∑ r : Fin M_tot, (h_ρ r i + g_ρ r)) - 2 * (d_tot i - t) := by
        have hadd : (∑ r : Fin M_tot, (2 * (n r).1 - S_other i r)) +
            ∑ r : Fin M_tot, S_other i r = 2 * N_t := by
          rw [← Finset.sum_add_distrib]
          calc ∑ r : Fin M_tot, ((2 * (n r).1 - S_other i r) + S_other i r)
              = ∑ r : Fin M_tot, 2 * (n r).1 :=
                Finset.sum_congr rfl fun r _ => Nat.sub_add_cancel (hge_n r)
            _ = 2 * ∑ r : Fin M_tot, (n r).1 := (Finset.mul_sum _ _ _).symm
            _ = 2 * N_t := by rw [hsum_n]
        omega
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simpa [hsum_sub] using htarget_le_S⟩, hsum_sub, fun ρ => ?_⟩
      dsimp only; have := hge_n ρ; omega
    · intro n₁ hn₁ n₂ hn₂ heq
      have hge₁ := (Finset.mem_filter.mp hn₁).2.2
      have hge₂ := (Finset.mem_filter.mp hn₂).2.2
      funext ρ; apply Fin.ext
      have hv := congrArg Fin.val (congrFun heq ρ)
      dsimp only at hv
      have := hge₁ ρ; have := hge₂ ρ; omega
    · intro e' he'
      have ⟨hsum_e', hpar_e'⟩ := (Finset.mem_filter.mp he').2
      have hsum_n : ∑ ρ : Fin M_tot, (S_other i ρ + (e' ρ).1) / 2 = N_t := by
        have h2 : 2 * ∑ ρ : Fin M_tot, (S_other i ρ + (e' ρ).1) / 2 = 2 * N_t := by
          rw [Finset.mul_sum]
          have heq : ∑ ρ : Fin M_tot, 2 * ((S_other i ρ + (e' ρ).1) / 2) =
              ∑ ρ : Fin M_tot, (S_other i ρ + (e' ρ).1) :=
            Finset.sum_congr rfl fun ρ _ => by have := hpar_e' ρ; omega
          rw [heq, Finset.sum_add_distrib, hsum_e', ← h2Nt_eq]
        omega
      let n : Fin M_tot → Fin (N_t + 1) := fun ρ =>
        ⟨(S_other i ρ + (e' ρ).1) / 2, by
          have hle : (S_other i ρ + (e' ρ).1) / 2 ≤
              ∑ r : Fin M_tot, (S_other i r + (e' r).1) / 2 :=
            Finset.single_le_sum (f := fun r => (S_other i r + (e' r).1) / 2)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ ρ)
          omega⟩
      refine ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsum_n, fun ρ => by
        dsimp only [n]; have := hpar_e' ρ; omega⟩, ?_⟩
      funext ρ; apply Fin.ext; dsimp only [n]; have := hpar_e' ρ; omega
    · intro _ _; rfl
  have h1 : (∑ t ∈ Finset.range (d_tot i), a_pf i t * (s - z i) ^ t / (s - z i) ^ (d_tot i)) =
      ∑ t ∈ Finset.range (d_tot i), ∑ e' ∈ box,
        if ∑ ρ : Fin M_tot, (e' ρ).1 =
            (∑ ρ : Fin M_tot, (h_ρ ρ i + g_ρ ρ)) - 2 * (d_tot i - t) then
          if ∀ ρ : Fin M_tot, (S_other i ρ + (e' ρ).1) % 2 = 0 then
            (s - z i) ^ t / (s - z i) ^ (d_tot i) *
              ∑ J : (∀ ρ : Fin M_tot, StrictPart (g_ρ ρ)),
                w_ξ J * ∏ ρ : Fin M_tot,
                  ((ε_f i ρ : F) * ∑ E : StrictPart (e' ρ).1,
                    pfaffianList (cauchyPairEntry z)
                      (cauchyVerts (updatePart (fun j => I j ρ) i E)) *
                      (twoPt (e' ρ).1 (g_ρ ρ) (h_ρ ρ i) (I i ρ) (J ρ) E : F))
          else 0
        else 0 := by
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [ha_expand t (Finset.mem_range.mp ht), mul_div_assoc, mul_comm _ ((s - z i) ^ t / _),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun e' _ => ?_
    split_ifs <;> simp
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun e' _ => ?_
  by_cases hlt_sum : ∑ ρ : Fin M_tot, (e' ρ).1 < ∑ ρ : Fin M_tot, (h_ρ ρ i + g_ρ ρ)
  · rw [if_pos hlt_sum]
    by_cases hpar : ∀ ρ : Fin M_tot, (S_other i ρ + (e' ρ).1) % 2 = 0
    · rw [if_pos hpar]
      let n_sum := ∑ ρ : Fin M_tot, (S_other i ρ + (e' ρ).1) / 2
      have h2n_sum : 2 * n_sum = (∑ ρ : Fin M_tot, S_other i ρ) + ∑ ρ : Fin M_tot, (e' ρ).1 := by
        dsimp only [n_sum]; rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun ρ _ => by have := hpar ρ; omega
      have hn_lt_D : n_sum < D_tot := by omega
      by_cases hge_t : D_tot - d_tot i ≤ n_sum
      · rw [if_pos hge_t]
        let t₀ := n_sum - (D_tot - d_tot i)
        have ht₀_lt : t₀ < d_tot i := by have := hdi_le_D i; omega
        have ht₀_eq : ∑ ρ : Fin M_tot, (e' ρ).1 =
            (∑ ρ : Fin M_tot, (h_ρ ρ i + g_ρ ρ)) - 2 * (d_tot i - t₀) := by
          have := hdi_le_D i; omega
        rw [Finset.sum_eq_single t₀]
        · rw [if_pos ht₀_eq, if_pos hpar]
        · intro t ht hne; have := Finset.mem_range.mp ht; rw [if_neg]; omega
        · intro h; exact absurd (Finset.mem_range.mpr ht₀_lt) h
      · rw [if_neg hge_t]
        refine Finset.sum_eq_zero fun t ht => ?_
        have := Finset.mem_range.mp ht; rw [if_neg]; have := hdi_le_D i; omega
    · rw [if_neg hpar]
      refine Finset.sum_eq_zero fun t _ => ?_
      split_ifs <;> rfl
  · rw [if_neg hlt_sum]
    refine Finset.sum_eq_zero fun t ht => ?_
    have := Finset.mem_range.mp ht; rw [if_neg]; omega

/-- Helper 4e: Local site-`i` restriction and price bound for each `(i, e')`-summand. -/
private lemma betaLower_term_price_le {F : Type} [Field F] {k M_tot : ℕ} {hk : 1 < k}
    (H : ScalePrice F k hk) (z : Fin k → F)
    (N : ℕ) (hN : 1 ≤ N) (B_N : ℝ)
    (lam : Fin k → ℝ) (μ : ℝ) (hlam : ∀ j : Fin k, 0 < lam j ∧ lam j ≤ μ)
    (hB : ∀ h : Fin k → ℕ, (cauchyTensorObj F z h).t ≠ 0 →
      Price.eval (some H) (cauchyTensorObj F z h) / (N : ℝ) -
        ∑ j : Fin k, lam j * normWidth N (h j) ^ 2 ≤ B_N)
    (h_ρ : Fin M_tot → Fin k → ℕ) (g_ρ : Fin M_tot → ℕ)
    (w_ξ : (∀ ρ : Fin M_tot, StrictPart (g_ρ ρ)) → F)
    (i : Fin k) (e' : Fin M_tot → ℕ)
    (hlt_sum : ∑ ρ : Fin M_tot, e' ρ < ∑ ρ : Fin M_tot, (h_ρ ρ i + g_ρ ρ))
    (c_scal : F) (ε_f : Fin M_tot → ℤ)
    (hne : (piTensorObj F (fun j => ∀ ρ : Fin M_tot, StrictPart (h_ρ ρ j))
      (fun I => c_scal *
        ∑ J : (∀ ρ : Fin M_tot, StrictPart (g_ρ ρ)),
          w_ξ J * ∏ ρ : Fin M_tot,
            ((ε_f ρ : F) * ∑ E : StrictPart (e' ρ),
              pfaffianList (cauchyPairEntry z) (cauchyVerts (updatePart (fun j => I j ρ) i E)) *
                (Classical.choose cauchy_cluster_fusion (e' ρ) (g_ρ ρ) (h_ρ ρ i)
                  (I i ρ) (J ρ) E : F)))).t ≠ 0) :
    Price.eval (some H)
      (piTensorObj F (fun j => ∀ ρ : Fin M_tot, StrictPart (h_ρ ρ j))
        (fun I => c_scal *
          ∑ J : (∀ ρ : Fin M_tot, StrictPart (g_ρ ρ)),
            w_ξ J * ∏ ρ : Fin M_tot,
              ((ε_f ρ : F) * ∑ E : StrictPart (e' ρ),
                pfaffianList (cauchyPairEntry z) (cauchyVerts (updatePart (fun j => I j ρ) i E)) *
                  (Classical.choose cauchy_cluster_fusion (e' ρ) (g_ρ ρ) (h_ρ ρ i)
                    (I i ρ) (J ρ) E : F)))) ≤
      ∑ ρ : Fin M_tot,
        (N : ℝ) * (B_N + (∑ j : Fin k, lam j * normWidth N (h_ρ ρ j) ^ 2) +
          μ * normWidth N (g_ρ ρ) ^ 2) := by
  let twoPt := Classical.choose cauchy_cluster_fusion
  let α_k (j : Fin k) : Type := ∀ ρ : Fin M_tot, StrictPart (h_ρ ρ j)
  let h_upd (ρ : Fin M_tot) : Fin k → ℕ := Function.update (h_ρ ρ) i (e' ρ)
  let α_upd (j : Fin k) : Type := ∀ ρ : Fin M_tot, StrictPart (h_upd ρ j)
  let c_upd (I' : ∀ j : Fin k, α_upd j) : F :=
    ∏ ρ : Fin M_tot, pfaffianList (cauchyPairEntry z) (cauchyVerts (fun j => I' j ρ))
  let M_mat : ∀ j : Fin k, α_upd j → α_k j → F := fun j v u =>
    if hj : j = i then
      c_scal * ∑ J : (∀ ρ : Fin M_tot, StrictPart (g_ρ ρ)),
        w_ξ J * ∏ ρ : Fin M_tot,
          ((ε_f ρ : F) *
            (twoPt (e' ρ) (g_ρ ρ) (h_ρ ρ i) (castPart (by rw [hj]) (u ρ)) (J ρ)
              (castPart (by simp [h_upd, hj]) (v ρ)) : F))
    else
      if ∀ ρ : Fin M_tot, (v ρ).1 = (u ρ).1 then 1 else 0
  have hrest : MME.TensorObj.Restrict
      (piTensorObj F α_k (fun I => c_scal *
        ∑ J : (∀ ρ : Fin M_tot, StrictPart (g_ρ ρ)),
          w_ξ J * ∏ ρ : Fin M_tot,
            ((ε_f ρ : F) * ∑ E : StrictPart (e' ρ),
              pfaffianList (cauchyPairEntry z) (cauchyVerts (updatePart (fun j => I j ρ) i E)) *
                (twoPt (e' ρ) (g_ρ ρ) (h_ρ ρ i) (I i ρ) (J ρ) E : F))))
      (piTensorObj F α_upd c_upd) := by
    apply piTensorObj_restrict_of_matrices α_k α_upd _ c_upd M_mat
    intro I
    have hLHS :
        c_scal * ∑ J : (∀ ρ : Fin M_tot, StrictPart (g_ρ ρ)),
            w_ξ J * ∏ ρ : Fin M_tot,
              ((ε_f ρ : F) * ∑ E : StrictPart (e' ρ),
                pfaffianList (cauchyPairEntry z) (cauchyVerts (updatePart (fun j => I j ρ) i E)) *
                  (twoPt (e' ρ) (g_ρ ρ) (h_ρ ρ i) (I i ρ) (J ρ) E : F)) =
        ∑ E_all : (∀ ρ : Fin M_tot, StrictPart (e' ρ)),
          (∏ ρ : Fin M_tot, pfaffianList (cauchyPairEntry z)
            (cauchyVerts (updatePart (fun j => I j ρ) i (E_all ρ)))) *
          (c_scal * ∑ J : (∀ ρ : Fin M_tot, StrictPart (g_ρ ρ)),
            w_ξ J * ∏ ρ : Fin M_tot,
              ((ε_f ρ : F) * (twoPt (e' ρ) (g_ρ ρ) (h_ρ ρ i) (I i ρ) (J ρ) (E_all ρ) : F))) := by
      have hprod_sum : ∀ J : (∀ ρ : Fin M_tot, StrictPart (g_ρ ρ)),
          (∏ ρ : Fin M_tot, ((ε_f ρ : F) * ∑ E : StrictPart (e' ρ),
            pfaffianList (cauchyPairEntry z) (cauchyVerts (updatePart (fun j => I j ρ) i E)) *
              (twoPt (e' ρ) (g_ρ ρ) (h_ρ ρ i) (I i ρ) (J ρ) E : F))) =
          ∑ E_all : (∀ ρ : Fin M_tot, StrictPart (e' ρ)),
            (∏ ρ : Fin M_tot, pfaffianList (cauchyPairEntry z)
              (cauchyVerts (updatePart (fun j => I j ρ) i (E_all ρ)))) *
            (∏ ρ : Fin M_tot, ((ε_f ρ : F) *
              (twoPt (e' ρ) (g_ρ ρ) (h_ρ ρ i) (I i ρ) (J ρ) (E_all ρ) : F))) := by
        intro J
        simp_rw [Finset.mul_sum]; rw [Fintype.prod_sum]
        refine Finset.sum_congr rfl fun E_all _ => ?_
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun ρ _ => by ring
      simp_rw [hprod_sum, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun E_all _ => ?_
      exact Finset.sum_congr rfl fun J _ => by ring
    rw [hLHS]
    let mkI' (E_all : ∀ ρ : Fin M_tot, StrictPart (e' ρ)) : ∀ j : Fin k, α_upd j :=
      fun j ρ => updatePart (fun r => I r ρ) i (E_all ρ) j
    have hmkI'_inj : Function.Injective mkI' := by
      intro E₁ E₂ heq; funext ρ; apply Subtype.ext
      have := congrArg Subtype.val (congrFun (congrFun heq i) ρ)
      simpa [mkI', updatePart] using this
    symm
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image mkI'))]
    · rw [Finset.sum_image (fun a _ b _ h => hmkI'_inj h)]
      refine Finset.sum_congr rfl fun E_all _ => ?_
      congr 1
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      have her_one : (∏ j ∈ Finset.univ.erase i, M_mat j (mkI' E_all j) (I j)) = 1 :=
        Finset.prod_eq_one fun j hj => by
          have hji := Finset.ne_of_mem_erase hj; simp [M_mat, hji, mkI', updatePart]
      rw [her_one, mul_one]; simp only [M_mat, dif_pos rfl]
      congr 1; refine Finset.sum_congr rfl fun J _ => ?_
      congr 1; refine Finset.prod_congr rfl fun ρ _ => ?_
      congr 1
      have hv_eq : castPart (by simp [h_upd]) (mkI' E_all i ρ) = E_all ρ := by
        apply Subtype.ext; simp [mkI', updatePart]
      rw [hv_eq]
    · intro I' _ hnot
      by_contra hnz; apply hnot; rw [Finset.mem_image]
      have hall_ne_i : ∀ j : Fin k, j ≠ i → ∀ ρ : Fin M_tot, (I' j ρ).1 = (I j ρ).1 := by
        intro j hji; by_contra hbad; apply hnz
        have hMj : M_mat j (I' j) (I j) = 0 := by simp [M_mat, hji, hbad]
        rw [Finset.prod_eq_zero (Finset.mem_univ j) hMj, mul_zero]
      refine ⟨fun ρ => castPart (by simp [h_upd]) (I' i ρ), Finset.mem_univ _, ?_⟩
      funext j ρ; apply Subtype.ext
      by_cases hj : j = i
      · subst hj; simp [mkI', updatePart]
      · simp [mkI', updatePart, hj, (hall_ne_i j hj ρ).symm]
  have hupd_ne : (piTensorObj F α_upd c_upd).t ≠ 0 := restrict_nonzero hrest hne
  have ⟨hfactors_upd_ne, heval_upd⟩ := price_eval_prod_cauchy H z h_upd hupd_ne
  have hmono := price_eval_mono (some H) hrest hne
  rw [heval_upd] at hmono
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hbound_upd : ∑ ρ : Fin M_tot, Price.eval (some H) (cauchyTensorObj F z (h_upd ρ)) ≤
      ∑ ρ : Fin M_tot, (N : ℝ) * (B_N + ∑ j : Fin k, lam j * normWidth N (h_upd ρ j) ^ 2) := by
    refine Finset.sum_le_sum fun ρ _ => ?_
    have hBρ := hB (h_upd ρ) (hfactors_upd_ne ρ)
    have := mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mp hBρ) (le_of_lt hNpos)
    rw [mul_div_cancel₀ _ (ne_of_gt hNpos)] at this
    linarith
  have hw_sq : ∀ m : ℕ, normWidth N m ^ 2 = (lambdaConst ^ 2 / (2 * (N : ℝ) ^ 2)) * (m : ℝ) := by
    intro m; unfold normWidth; rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
  have hdiff :
      (∑ ρ : Fin M_tot, ∑ j : Fin k, lam j * normWidth N (h_upd ρ j) ^ 2) ≤
      (∑ ρ : Fin M_tot, ((∑ j : Fin k, lam j * normWidth N (h_ρ ρ j) ^ 2) +
        μ * normWidth N (g_ρ ρ) ^ 2)) := by
    have hsplit_upd : ∀ ρ : Fin M_tot,
        (∑ j : Fin k, lam j * normWidth N (h_upd ρ j) ^ 2) =
        (∑ j ∈ Finset.univ.erase i, lam j * normWidth N (h_ρ ρ j) ^ 2) +
          lam i * normWidth N (e' ρ) ^ 2 := fun ρ => by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), add_comm]
      congr 1
      · exact Finset.sum_congr rfl fun j hj => by simp [h_upd, Finset.ne_of_mem_erase hj]
      · simp [h_upd]
    have hsplit_orig : ∀ ρ : Fin M_tot,
        (∑ j : Fin k, lam j * normWidth N (h_ρ ρ j) ^ 2) =
        (∑ j ∈ Finset.univ.erase i, lam j * normWidth N (h_ρ ρ j) ^ 2) +
          lam i * normWidth N (h_ρ ρ i) ^ 2 := fun ρ => by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), add_comm]
    simp_rw [hsplit_upd, hsplit_orig, Finset.sum_add_distrib]
    have h1 : (∑ ρ : Fin M_tot, lam i * normWidth N (e' ρ) ^ 2) ≤
        (∑ ρ : Fin M_tot, lam i * normWidth N (h_ρ ρ i) ^ 2) +
          ∑ ρ : Fin M_tot, lam i * normWidth N (g_ρ ρ) ^ 2 := by
      simp_rw [hw_sq, ← mul_assoc, ← Finset.mul_sum, ← mul_add, ← Finset.sum_add_distrib]
      refine mul_le_mul_of_nonneg_left ?_ (by have := (hlam i).1; positivity)
      have hlt_cast : ((∑ ρ : Fin M_tot, e' ρ : ℕ) : ℝ) ≤
          ((∑ ρ : Fin M_tot, (h_ρ ρ i + g_ρ ρ) : ℕ) : ℝ) :=
        Nat.cast_le.mpr (le_of_lt hlt_sum)
      simpa [Nat.cast_sum, Nat.cast_add] using hlt_cast
    have h2 : (∑ ρ : Fin M_tot, lam i * normWidth N (g_ρ ρ) ^ 2) ≤
        ∑ ρ : Fin M_tot, μ * normWidth N (g_ρ ρ) ^ 2 :=
      Finset.sum_le_sum fun ρ _ => mul_le_mul_of_nonneg_right (hlam i).2 (sq_nonneg _)
    linarith
  have hle_Bsum :
      (∑ ρ : Fin M_tot, (N : ℝ) * (B_N + ∑ j : Fin k, lam j * normWidth N (h_upd ρ j) ^ 2)) ≤
      ∑ ρ : Fin M_tot,
        (N : ℝ) * (B_N + (∑ j : Fin k, lam j * normWidth N (h_ρ ρ j) ^ 2) +
          μ * normWidth N (g_ρ ρ) ^ 2) := by
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hmul := mul_le_mul_of_nonneg_left hdiff (le_of_lt hNpos)
    simp_rw [Finset.sum_add_distrib, mul_add, ← Finset.mul_sum] at hmul
    linarith
  exact le_trans (le_trans hmono hbound_upd) hle_Bsum

/-- Core `eq:one-more-leg` beta-lower bound for products of cleared-denominator Cauchy tensors. -/
private lemma betaLower_cauchy_prod_le {F : Type} [Field F] [Infinite F]
    {k : ℕ} (hk : 1 < k) (H : ScalePrice F k hk)
    (z : Fin k → F) (hz : Function.Injective z)
    (N R_N : ℕ) (hN : 1 ≤ N) (hRN : 1 ≤ R_N)
    (B_N : ℝ) (hBN_nonneg : 0 ≤ B_N)
    (lam : Fin k → ℝ) (μ : ℝ) (hlam : ∀ j : Fin k, 0 < lam j ∧ lam j ≤ μ)
    (hB : ∀ h : Fin k → ℕ, (cauchyTensorObj F z h).t ≠ 0 →
      Price.eval (some H) (cauchyTensorObj F z h) / (N : ℝ) -
        ∑ j : Fin k, lam j * normWidth N (h j) ^ 2 ≤ B_N) :
    let ι := (Fin k → Fin (R_N + 1)) × Fin (R_N + 1)
    let dims (p : ι) (s : Fin (k + 1)) : ℕ :=
      strictPartDim ((Fin.snoc (fun j => (p.1 j).1) p.2.1 : Fin (k + 1) → ℕ) s)
    ∃ U : ∀ p : ι, (∀ s : Fin (k + 1), Fin (dims p s)) → Polynomial F,
      let T : ι → F → MME.TensorObj F (k + 1) :=
        fun p s => coordTensor F (dims p) (fun idx => (U p idx).eval s)
      let h_bd : ι → ℝ := fun p =>
        (N : ℝ) * (B_N + (∑ j : Fin k, lam j * normWidth N (p.1 j).1 ^ 2) +
          μ * normWidth N p.2.1 ^ 2) +
        H.scale * Real.log (3 * (k : ℝ) * (2 * (R_N : ℝ) + 1))
      (∀ (p : ι) (s : F), (∀ j : Fin k, s ≠ z j) →
        Nonempty (TensorLinEquiv (T p s)
          (cauchyTensorObj F (Fin.snoc z s) (Fin.snoc (fun j => (p.1 j).1) p.2.1)))) ∧
      (∀ (l : List ι) (s : F), l ≠ [] → (∀ j : Fin k, s ≠ z j) → (∀ p ∈ l, (T p s).t ≠ 0) →
        Price.betaLower (some H)
          (l.foldr (fun p acc => MME.TensorObj.kron (T p s) acc) MME.TensorObj.oneObj) ≤
          (l.map h_bd).sum) := by
  intro ι dims
  let h_of (p : ι) : Fin k → ℕ := fun j => (p.1 j).1
  let g_of (p : ι) : ℕ := p.2.1
  let m_of (p : ι) : Fin (k + 1) → ℕ := Fin.snoc (h_of p) (g_of p)
  have hclear : ∀ (p : ι) (I : ∀ s : Fin (k + 1), StrictPart (m_of p s)),
      ∃ P : Polynomial F,
        (∀ s : F, (∀ j : Fin k, s ≠ z j) →
          P.eval s = (∏ j : Fin k, (s - z j) ^ ((h_of p j + g_of p) / 2)) *
            pfaffianList (cauchyPairEntry (Fin.snoc z s)) (cauchyVerts I)) ∧
        (P = 0 ∨ P.natDegree ≤ ∑ j : Fin k, (h_of p j + g_of p) / 2) ∧
        (0 < g_of p → P = 0 ∨ P.natDegree < ∑ j : Fin k, (h_of p j + g_of p) / 2) := by
    intro p I
    obtain ⟨P, h1, h2, h3⟩ := pfaffianList_rational_clear z (cauchyVerts I)
    have hsite : ∀ j : Fin k, siteSum (cauchyVerts I) j = h_of p j := fun j => by
      rw [siteSum_cauchyVerts]; simp [m_of]
    have hlast : lastSum (cauchyVerts I) = g_of p := by
      rw [lastSum_cauchyVerts]; simp [m_of]
    have hQev : ∀ s, (Q_list z (cauchyVerts I)).eval s =
        ∏ j : Fin k, (s - z j) ^ ((h_of p j + g_of p) / 2) := fun s => by
      rw [Q_list_eval]; exact Finset.prod_congr rfl fun j _ => by rw [hsite j, hlast]
    have hQdeg : (Q_list z (cauchyVerts I)).natDegree =
        ∑ j : Fin k, (h_of p j + g_of p) / 2 := by
      rw [Q_list_natDegree]; exact Finset.sum_congr rfl fun j _ => by rw [hsite j, hlast]
    refine ⟨P, fun s hs => by rw [← hQev s]; exact h1 s hs,
      by rw [← hQdeg]; exact h2, fun hg => by rw [← hQdeg]; exact h3 (hlast.symm ▸ hg)⟩
  let P_hg (p : ι) (I : ∀ s : Fin (k + 1), StrictPart (m_of p s)) : Polynomial F :=
    Classical.choose (hclear p I)
  have hP_hg : ∀ (p : ι) (I : ∀ s : Fin (k + 1), StrictPart (m_of p s)),
      (∀ s : F, (∀ j : Fin k, s ≠ z j) →
        (P_hg p I).eval s = (∏ j : Fin k, (s - z j) ^ ((h_of p j + g_of p) / 2)) *
          pfaffianList (cauchyPairEntry (Fin.snoc z s)) (cauchyVerts I)) ∧
      (P_hg p I = 0 ∨ (P_hg p I).natDegree ≤ ∑ j : Fin k, (h_of p j + g_of p) / 2) ∧
      (0 < g_of p → P_hg p I = 0 ∨ (P_hg p I).natDegree < ∑ j : Fin k, (h_of p j + g_of p) / 2) :=
    fun p I => Classical.choose_spec (hclear p I)
  let U (p : ι) (idx : ∀ s : Fin (k + 1), Fin (dims p s)) : Polynomial F :=
    P_hg p (fun s => (Fintype.equivFin (StrictPart (m_of p s))).symm (idx s))
  have hTeq_pi : ∀ (p : ι) (s : F), (∀ j : Fin k, s ≠ z j) →
      TensorLinEquiv (coordTensor F (dims p) (fun idx => (U p idx).eval s))
        (piTensorObj F (fun site => StrictPart (m_of p site))
          (fun I => pfaffianList (cauchyPairEntry (Fin.snoc z s)) (cauchyVerts I))) := by
    intro p s hs
    let q_val : F := ∏ j : Fin k, (s - z j) ^ ((h_of p j + g_of p) / 2)
    have hq_ne : q_val ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (sub_ne_zero.mpr (hs j))
    have h1 := piTensorObj_equiv_coordTensor (K := F) (fun site => StrictPart (m_of p site))
      (fun I => q_val * pfaffianList (cauchyPairEntry (Fin.snoc z s)) (cauchyVerts I))
    have h2 := piTensorObj_smul_linEquiv (K := F) (by omega : 0 < k + 1)
      (fun site => StrictPart (m_of p site))
      (fun I => pfaffianList (cauchyPairEntry (Fin.snoc z s)) (cauchyVerts I)) hq_ne
    have hcoord_eq : coordTensor F (dims p) (fun idx => (U p idx).eval s) =
        coordTensor F (fun site => Fintype.card (StrictPart (m_of p site)))
          (fun idx => q_val * pfaffianList (cauchyPairEntry (Fin.snoc z s))
            (cauchyVerts (fun site => (Fintype.equivFin (StrictPart (m_of p site))).symm (idx site)))) := by
      congr 1; funext idx; exact (hP_hg p _).1 s hs
    exact hcoord_eq ▸ (h1.symm.trans h2)
  refine ⟨U, ?_, ?_⟩
  · intro p s hs
    exact ⟨(hTeq_pi p s hs).trans
      (cauchyTensorObj_equiv_piTensorObj (Fin.snoc z s) (m_of p)).symm⟩
  · intro l s hl hs hall_ne
    let T : ι → F → MME.TensorObj F (k + 1) :=
      fun p s => coordTensor F (dims p) (fun idx => (U p idx).eval s)
    let h_bd : ι → ℝ := fun p =>
      (N : ℝ) * (B_N + (∑ j : Fin k, lam j * normWidth N (p.1 j).1 ^ 2) +
        μ * normWidth N p.2.1 ^ 2) +
      H.scale * Real.log (3 * (k : ℝ) * (2 * (R_N : ℝ) + 1))
    have hlog_nn : 0 ≤ H.scale * Real.log (3 * (k : ℝ) * (2 * (R_N : ℝ) + 1)) := by
      apply mul_nonneg (le_of_lt H.scale_pos)
      apply Real.log_nonneg
      have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hRN1 : (1 : ℝ) ≤ (R_N : ℝ) := by exact_mod_cast hRN
      nlinarith
    have hhbd_nonneg : ∀ p : ι, 0 ≤ h_bd p := by
      intro p
      have hμ_pos : 0 < μ := by have := hlam ⟨0, by omega⟩; linarith
      have hsum_nn : 0 ≤ ∑ j : Fin k, lam j * normWidth N (p.1 j).1 ^ 2 :=
        Finset.sum_nonneg fun j _ => mul_nonneg (le_of_lt (hlam j).1) (sq_nonneg _)
      have h1 : 0 ≤ (N : ℝ) * (B_N + (∑ j : Fin k, lam j * normWidth N (p.1 j).1 ^ 2) +
          μ * normWidth N p.2.1 ^ 2) :=
        mul_nonneg (Nat.cast_nonneg N) (by nlinarith [sq_nonneg (normWidth N p.2.1)])
      linarith
    apply Real.sSup_le
    · intro r hr
      rcases hr with ⟨n, hn, ξ, hcl_ne, rfl⟩
      rw [div_le_iff₀ (by exact_mod_cast hn : (0 : ℝ) < (n : ℝ))]
      have hlen_pos : 0 < l.length := List.length_pos_of_ne_nil hl
      let M_tot : ℕ := n * l.length
      have hM_pos : 0 < M_tot := Nat.mul_pos hn hlen_pos
      let idx_flat (ρ : Fin M_tot) : ι := l[(finProdFinEquiv.symm ρ).2.1]
      let h_ρ (ρ : Fin M_tot) : Fin k → ℕ := h_of (idx_flat ρ)
      let g_ρ (ρ : Fin M_tot) : ℕ := g_of (idx_flat ρ)
      let α_k (j : Fin k) : Type := ∀ ρ : Fin M_tot, StrictPart (h_ρ ρ j)
      have hsum_hbd : ∑ ρ : Fin M_tot, h_bd (idx_flat ρ) = (l.map h_bd).sum * (n : ℝ) := by
        rw [← Fintype.sum_equiv (finProdFinEquiv : (Fin n × Fin l.length) ≃ Fin M_tot)
          (fun p => h_bd (l[p.2.1])) (fun ρ => h_bd (idx_flat ρ))
          (fun p => by
            dsimp only [idx_flat]
            exact congrArg (fun x : Fin l.length => h_bd l[x.1])
              (congrArg Prod.snd (finProdFinEquiv.symm_apply_apply p)).symm)]
        rw [Fintype.sum_prod_type]
        trans (∑ _x : Fin n, ∑ y : Fin l.length, h_bd (l[y.1]))
        · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => rfl
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
        congr 1
        rw [← List.sum_ofFn]
        congr 1
        apply List.ext_getElem (by simp)
        intro i h1 h2; simp
      obtain ⟨w_ξ, ⟨hcl_eq⟩⟩ :=
        betaLower_flat_closure_equiv z s h_of g_of (fun p => T p s) (fun p => hTeq_pi p s hs) l n ξ
      let c_closed (I : ∀ j : Fin k, α_k j) : F :=
        ∑ J : (∀ ρ : Fin M_tot, StrictPart (g_ρ ρ)),
          w_ξ J * ∏ ρ : Fin M_tot,
            pfaffianList (cauchyPairEntry (Fin.snoc z s))
              (cauchyVerts (snocPart (fun j => I j ρ) (J ρ)))
      have hT_ne : (piTensorObj F α_k c_closed).t ≠ 0 := hcl_eq.nonzero_iff.mp hcl_ne
      rw [(price_eval_congr_iso (some H) hcl_eq.toIsomorphic hcl_ne).2, ← hsum_hbd]
      have hH_even : ∀ ρ : Fin M_tot, ((∑ j : Fin k, h_ρ ρ j) + g_ρ ρ) % 2 = 0 := by
        intro ρ
        have hmem : idx_flat ρ ∈ l := List.getElem_mem _
        have hne_p : (cauchyTensorObj F (Fin.snoc z s) (m_of (idx_flat ρ))).t ≠ 0 := by
          have h1 := (hTeq_pi (idx_flat ρ) s hs).trans
            (cauchyTensorObj_equiv_piTensorObj (Fin.snoc z s) (m_of (idx_flat ρ))).symm
          exact h1.nonzero_iff.mp (hall_ne (idx_flat ρ) hmem)
        by_contra hnot
        have hodd : (∑ a : Fin (k + 1), m_of (idx_flat ρ) a) % 2 = 1 := by
          rw [Fin.sum_univ_castSucc]
          simp only [m_of, Fin.snoc_castSucc, Fin.snoc_last]
          change ((∑ j : Fin k, h_ρ ρ j) + g_ρ ρ) % 2 = 1; omega
        exact hne_p (cauchy_zero_of_odd_sum (Fin.snoc z s) (m_of (idx_flat ρ)) hodd)
      by_cases hall_g0 : ∀ ρ : Fin M_tot, g_ρ ρ = 0
      · have ⟨hfac_ne, heval_eq⟩ := betaLower_case_all_g_zero H z s h_ρ g_ρ hall_g0 w_ξ hT_ne
        rw [heval_eq]
        refine Finset.sum_le_sum fun ρ _ => ?_
        have hBρ := hB (h_ρ ρ) (hfac_ne ρ)
        have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
        have hle1 : Price.eval (some H) (cauchyTensorObj F z (h_ρ ρ)) ≤
            (N : ℝ) * (B_N + ∑ j : Fin k, lam j * normWidth N (h_ρ ρ j) ^ 2) := by
          have := mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mp hBρ) (le_of_lt hNpos)
          rw [mul_div_cancel₀ _ (ne_of_gt hNpos)] at this; linarith
        have hμ_nn : 0 ≤ (N : ℝ) * (μ * normWidth N (g_ρ ρ) ^ 2) := by
          have hμp : 0 < μ := by have := hlam ⟨0, by omega⟩; linarith
          positivity
        dsimp only [h_bd, h_ρ, g_ρ, h_of, g_of] at hle1 hμ_nn ⊢; linarith
      · push Not at hall_g0
        obtain ⟨ρ₀, hρ₀_ne⟩ := hall_g0
        have hρ₀_pos : 0 < g_ρ ρ₀ := Nat.pos_of_ne_zero hρ₀_ne
        have hbd_ρ : ∀ ρ : Fin M_tot, (∀ j : Fin k, h_ρ ρ j ≤ R_N) ∧ g_ρ ρ ≤ R_N := fun ρ =>
          ⟨fun j => Nat.le_of_lt_succ ((idx_flat ρ).1 j).2, Nat.le_of_lt_succ (idx_flat ρ).2.2⟩
        obtain ⟨ε_f, hc_decomp⟩ := betaLower_partial_frac_decomp z hz s hs h_ρ g_ρ hbd_ρ hH_even
          ρ₀ hρ₀_pos (fun ρ => P_hg (idx_flat ρ))
          (fun ρ I' s' hs' => (hP_hg (idx_flat ρ) I').1 s' hs')
          (fun ρ I' => (hP_hg (idx_flat ρ) I').2.1)
          (fun I' => (hP_hg (idx_flat ρ₀) I').2.2 hρ₀_pos) w_ξ
        let S_bound := 2 * R_N * M_tot
        let box : Finset (Fin M_tot → Fin (S_bound + 1)) :=
          Finset.univ.filter (fun e' => ∑ ρ : Fin M_tot, (e' ρ).1 ≤ S_bound)
        let S_other (i : Fin k) (ρ : Fin M_tot) := ∑ j ∈ Finset.univ.erase i, h_ρ ρ j
        let d_tot (j : Fin k) := ∑ ρ : Fin M_tot, (h_ρ ρ j + g_ρ ρ) / 2
        let D_tot := ∑ ρ : Fin M_tot, ((∑ j : Fin k, h_ρ ρ j) + g_ρ ρ) / 2
        let c_term (ie : Fin k × (Fin M_tot → Fin (S_bound + 1))) (I : ∀ j : Fin k, α_k j) : F :=
          let i := ie.1; let e' := ie.2
          if ∑ ρ : Fin M_tot, (e' ρ).1 < ∑ ρ : Fin M_tot, (h_ρ ρ i + g_ρ ρ) then
            if ∀ ρ : Fin M_tot, (S_other i ρ + (e' ρ).1) % 2 = 0 then
              let n_sum := ∑ ρ : Fin M_tot, (S_other i ρ + (e' ρ).1) / 2
              if D_tot - d_tot i ≤ n_sum then
                let t := n_sum - (D_tot - d_tot i)
                (s - z i) ^ t / (s - z i) ^ (d_tot i) *
                  ∑ J : (∀ ρ : Fin M_tot, StrictPart (g_ρ ρ)),
                    w_ξ J * ∏ ρ : Fin M_tot,
                      ((ε_f i ρ : F) * ∑ E : StrictPart (e' ρ).1,
                        pfaffianList (cauchyPairEntry z)
                          (cauchyVerts (updatePart (fun j => I j ρ) i E)) *
                          (Classical.choose cauchy_cluster_fusion (e' ρ).1 (g_ρ ρ) (h_ρ ρ i)
                            (I i ρ) (J ρ) E : F))
              else 0
            else 0
          else 0
        let B_sum : ℝ := ∑ ρ : Fin M_tot,
          (N : ℝ) * (B_N + (∑ j : Fin k, lam j * normWidth N (h_ρ ρ j) ^ 2) +
            μ * normWidth N (g_ρ ρ) ^ 2)
        let S_idx := (Finset.univ : Finset (Fin k)) ×ˢ box
        have hS_ne : 0 < S_idx.card := by
          rw [Finset.card_pos]
          exact ⟨(⟨0, by omega⟩, fun _ => ⟨0, Nat.succ_pos _⟩),
            Finset.mem_product.mpr ⟨Finset.mem_univ _,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩⟩
        let c_fin (q : Fin S_idx.card) (I : ∀ j : Fin k, α_k j) : F :=
          c_term ((Fintype.equivFin { x // x ∈ S_idx }).symm (finCongr (Fintype.card_coe S_idx).symm q)).1 I
        have hc_eq_fin : c_closed = fun I => ∑ q : Fin S_idx.card, c_fin q I := by
          funext I
          dsimp only [c_closed]
          rw [hc_decomp I, ← Finset.sum_attach S_idx (fun ie => c_term ie I)]
          symm
          exact Fintype.sum_equiv
            ((finCongr (Fintype.card_coe S_idx).symm).trans (Fintype.equivFin { x // x ∈ S_idx }).symm)
            _ _ (fun _ => rfl)
        have hterm_le : ∀ q : Fin S_idx.card, (piTensorObj F α_k (c_fin q)).t ≠ 0 →
            Price.eval (some H) (piTensorObj F α_k (c_fin q)) ≤ B_sum := by
          intro q hq_ne
          let ie := ((Fintype.equivFin { x // x ∈ S_idx }).symm (finCongr (Fintype.card_coe S_idx).symm q)).1
          let i := ie.1; let e' := ie.2
          have hlt_sum : ∑ ρ : Fin M_tot, (e' ρ).1 < ∑ ρ : Fin M_tot, (h_ρ ρ i + g_ρ ρ) := by
            by_contra hnot; apply hq_ne; rw [piTensorObj_t_eq_zero_iff]
            intro I; change c_term (i, e') I = 0; dsimp only [c_term]; rw [if_neg hnot]
          have hpar : ∀ ρ : Fin M_tot, (S_other i ρ + (e' ρ).1) % 2 = 0 := by
            by_contra hnot; apply hq_ne; rw [piTensorObj_t_eq_zero_iff]
            intro I; change c_term (i, e') I = 0; dsimp only [c_term]; rw [if_pos hlt_sum, if_neg hnot]
          let n_sum := ∑ ρ : Fin M_tot, (S_other i ρ + (e' ρ).1) / 2
          have hge_t : D_tot - d_tot i ≤ n_sum := by
            by_contra hnot; apply hq_ne; rw [piTensorObj_t_eq_zero_iff]
            intro I; change c_term (i, e') I = 0
            dsimp only [c_term]; rw [if_pos hlt_sum, if_pos hpar, if_neg hnot]
          have hc_fin_eq : c_fin q = fun I =>
              (s - z i) ^ (n_sum - (D_tot - d_tot i)) / (s - z i) ^ (d_tot i) *
                ∑ J : (∀ ρ : Fin M_tot, StrictPart (g_ρ ρ)),
                  w_ξ J * ∏ ρ : Fin M_tot,
                    ((ε_f i ρ : F) * ∑ E : StrictPart (e' ρ).1,
                      pfaffianList (cauchyPairEntry z)
                        (cauchyVerts (updatePart (fun j => I j ρ) i E)) *
                        (Classical.choose cauchy_cluster_fusion (e' ρ).1 (g_ρ ρ) (h_ρ ρ i)
                          (I i ρ) (J ρ) E : F)) := by
            funext I; change c_term (i, e') I = _
            dsimp only [c_term]; rw [if_pos hlt_sum, if_pos hpar, if_pos hge_t]
          rw [hc_fin_eq] at hq_ne ⊢
          exact betaLower_term_price_le H z N hN B_N lam μ hlam hB h_ρ g_ρ w_ξ i
            (fun ρ => (e' ρ).1) hlt_sum _ (ε_f i) hq_ne
        have hsb := price_eval_piTensorObj_sum_bound (some H) α_k hS_ne c_fin B_sum
          (hc_eq_fin ▸ hT_ne) hterm_le
        rw [← hc_eq_fin] at hsb
        have hcard_le : (S_idx.card : ℝ) ≤ (3 * (k : ℝ) * (2 * (R_N : ℝ) + 1)) ^ M_tot := by
          have hbox := stars_and_bars_card_le (M := M_tot) (a := 2 * R_N) hM_pos
          have hScard : (S_idx.card : ℝ) = (k : ℝ) * (box.card : ℝ) := by
            simp [S_idx, Finset.card_product]
          rw [hScard]
          have hbase_nn : (0 : ℝ) ≤ 3 * ((2 * R_N + 1 : ℕ) : ℝ) := by positivity
          have hk_le_pow : (k : ℝ) ≤ (k : ℝ) ^ M_tot := by
            have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
            calc (k : ℝ) = (k : ℝ) ^ 1 := (pow_one _).symm
              _ ≤ (k : ℝ) ^ M_tot := pow_le_pow_right₀ hk1 hM_pos
          calc (k : ℝ) * (box.card : ℝ)
              ≤ (k : ℝ) * (3 * ((2 * R_N + 1 : ℕ) : ℝ)) ^ M_tot :=
                mul_le_mul_of_nonneg_left hbox (Nat.cast_nonneg k)
            _ ≤ (k : ℝ) ^ M_tot * (3 * ((2 * R_N + 1 : ℕ) : ℝ)) ^ M_tot :=
                mul_le_mul_of_nonneg_right hk_le_pow (pow_nonneg hbase_nn M_tot)
            _ = ((k : ℝ) * (3 * ((2 * R_N + 1 : ℕ) : ℝ))) ^ M_tot := (mul_pow _ _ _).symm
            _ = (3 * (k : ℝ) * (2 * (R_N : ℝ) + 1)) ^ M_tot := by congr 1; push_cast; ring
        have hlog_le : Real.log (S_idx.card : ℝ) ≤
            (M_tot : ℝ) * Real.log (3 * (k : ℝ) * (2 * (R_N : ℝ) + 1)) := by
          calc Real.log (S_idx.card : ℝ)
              ≤ Real.log ((3 * (k : ℝ) * (2 * (R_N : ℝ) + 1)) ^ M_tot) :=
                Real.log_le_log (by exact_mod_cast hS_ne) hcard_le
            _ = (M_tot : ℝ) * Real.log (3 * (k : ℝ) * (2 * (R_N : ℝ) + 1)) := Real.log_pow _ _
        have hsum_hbd_eq : ∑ ρ : Fin M_tot, h_bd (idx_flat ρ) =
            B_sum + H.scale * ((M_tot : ℝ) * Real.log (3 * (k : ℝ) * (2 * (R_N : ℝ) + 1))) := by
          dsimp only [h_bd, B_sum]
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
        rw [hsum_hbd_eq]
        have hmul := mul_le_mul_of_nonneg_left hlog_le (le_of_lt H.scale_pos)
        have hsc : Price.scale (some H) = H.scale := rfl
        rw [hsc] at hsb
        change Price.eval (some H) (piTensorObj F α_k c_closed) ≤ _
        linarith
    · exact List.sum_nonneg fun x hx => by
        rcases List.mem_map.mp hx with ⟨p, _, rfl⟩
        exact hhbd_nonneg p

/-! ### Module 5: Lagrange extraction, two-point right inversion, and `Q_N ≥ E - η` -/

/-- Elementary `log (K * N^2) / √N ≤ δ` bound without `rpow`. -/
private lemma log_div_sqrt_le (K δ : ℝ) (hK : 1 ≤ K) (hδ : 0 < δ) :
    ∃ N_log : ℕ, 1 ≤ N_log ∧
      ∀ N : ℕ, N_log ≤ N →
        Real.log (K * (N : ℝ) ^ 2) / Real.sqrt (N : ℝ) ≤ δ := by
  let N_log : ℕ := max 1 (max (Nat.ceil ((2 * Real.log K / δ) ^ 2)) (Nat.ceil ((16 / δ) ^ 4)))
  refine ⟨N_log, le_max_left _ _, fun N hN => ?_⟩
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) hN
  have hNpos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le zero_lt_one hN1
  have hKpos : (0 : ℝ) < K := lt_of_lt_of_le zero_lt_one hK
  have hsqN_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
  have hq_pos : 0 < Real.sqrt (Real.sqrt (N : ℝ)) := Real.sqrt_pos.mpr hsqN_pos
  have hlogK_nn : 0 ≤ Real.log K := Real.log_nonneg hK
  have h1 : Real.log K / Real.sqrt (N : ℝ) ≤ δ / 2 := by
    have hceil : (2 * Real.log K / δ) ^ 2 ≤ (N : ℝ) :=
      le_trans (Nat.le_ceil _) (by
        exact_mod_cast le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN)
    have hsq : 2 * Real.log K / δ ≤ Real.sqrt (N : ℝ) :=
      Real.le_sqrt_of_sq_le hceil
    rw [div_le_iff₀ hsqN_pos]
    have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ δ / 2)
    have hsimp : δ / 2 * (2 * Real.log K / δ) = Real.log K := by field_simp
    linarith
  have h2 : 2 * Real.log (N : ℝ) / Real.sqrt (N : ℝ) ≤ δ / 2 := by
    have hpow4 : (Real.sqrt (Real.sqrt (N : ℝ))) ^ 4 = (N : ℝ) := by
      have ha : (Real.sqrt (Real.sqrt (N : ℝ))) ^ 2 = Real.sqrt (N : ℝ) :=
        Real.sq_sqrt (le_of_lt hsqN_pos)
      have hb : (Real.sqrt (N : ℝ)) ^ 2 = (N : ℝ) := Real.sq_sqrt (le_of_lt hNpos)
      calc (Real.sqrt (Real.sqrt (N : ℝ))) ^ 4
          = ((Real.sqrt (Real.sqrt (N : ℝ))) ^ 2) ^ 2 := by ring
        _ = (Real.sqrt (N : ℝ)) ^ 2 := by rw [ha]
        _ = (N : ℝ) := hb
    have hlogN_le : Real.log (N : ℝ) ≤ 4 * Real.sqrt (Real.sqrt (N : ℝ)) := by
      have h1' : Real.log (N : ℝ) = 4 * Real.log (Real.sqrt (Real.sqrt (N : ℝ))) := by
        calc Real.log (N : ℝ) = Real.log ((Real.sqrt (Real.sqrt (N : ℝ))) ^ 4) := by rw [hpow4]
          _ = 4 * Real.log (Real.sqrt (Real.sqrt (N : ℝ))) := by rw [Real.log_pow]; norm_num
      have h2' : Real.log (Real.sqrt (Real.sqrt (N : ℝ))) ≤ Real.sqrt (Real.sqrt (N : ℝ)) := by
        linarith [Real.log_le_sub_one_of_pos hq_pos]
      linarith
    have hceil : (16 / δ) ^ 4 ≤ (N : ℝ) :=
      le_trans (Nat.le_ceil _) (by
        exact_mod_cast le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN)
    have hq_ge : 16 / δ ≤ Real.sqrt (Real.sqrt (N : ℝ)) := by
      have hsq1 : (16 / δ) ^ 2 ≤ Real.sqrt (N : ℝ) :=
        Real.le_sqrt_of_sq_le (by
          calc ((16 / δ) ^ 2) ^ 2 = (16 / δ) ^ 4 := by ring
            _ ≤ (N : ℝ) := hceil)
      exact Real.le_sqrt_of_sq_le hsq1
    rw [div_le_iff₀ hsqN_pos]
    have hsq_eq : Real.sqrt (N : ℝ) = Real.sqrt (Real.sqrt (N : ℝ)) * Real.sqrt (Real.sqrt (N : ℝ)) := by
      rw [← sq, Real.sq_sqrt (le_of_lt hsqN_pos)]
    have hmul := mul_le_mul_of_nonneg_left hq_ge (by positivity : (0 : ℝ) ≤ δ / 2 * Real.sqrt (Real.sqrt (N : ℝ)))
    have hsimp : δ / 2 * Real.sqrt (Real.sqrt (N : ℝ)) * (16 / δ) = 8 * Real.sqrt (Real.sqrt (N : ℝ)) := by
      field_simp; ring
    have hstep : 8 * Real.sqrt (Real.sqrt (N : ℝ)) ≤ δ / 2 * Real.sqrt (N : ℝ) := by
      calc 8 * Real.sqrt (Real.sqrt (N : ℝ))
          = δ / 2 * Real.sqrt (Real.sqrt (N : ℝ)) * (16 / δ) := hsimp.symm
        _ ≤ δ / 2 * Real.sqrt (Real.sqrt (N : ℝ)) * Real.sqrt (Real.sqrt (N : ℝ)) := hmul
        _ = δ / 2 * (Real.sqrt (Real.sqrt (N : ℝ)) * Real.sqrt (Real.sqrt (N : ℝ))) := by ring
        _ = δ / 2 * Real.sqrt (N : ℝ) := by rw [← hsq_eq]
    linarith
  have hlog_split : Real.log (K * (N : ℝ) ^ 2) = Real.log K + 2 * Real.log (N : ℝ) := by
    rw [Real.log_mul (ne_of_gt hKpos) (pow_ne_zero 2 (ne_of_gt hNpos)), Real.log_pow]
    norm_num
  rw [hlog_split, add_div]
  linarith

/-- Lagrange extraction of the fused Laurent coefficient tensor `Θ_h` from evaluations of
`C((e[i ↦ h_val], g); (z, s))` at `D_poly + 1` points `s = z i + w t ∈ F \ {z_j}`. -/
private lemma theta_h_price_le {F : Type} [Field F] [Infinite F]
    {k : ℕ} (hk : 1 < k) (P_ext : Price F (k + 1) (by omega))
    (z : Fin k → F) (hz : Function.Injective z) (i : Fin k)
    (e : Fin k → ℕ) (he_even : (∑ j : Fin k, e j) % 2 = 0)
    (g h_val : ℕ) (B : ℝ)
    (hP_bd : ∀ s : F, (∀ j : Fin k, s ≠ z j) →
      (cauchyTensorObj F (Fin.snoc z s) (Fin.snoc (Function.update e i h_val) g)).t ≠ 0 →
      P_ext.eval (cauchyTensorObj F (Fin.snoc z s)
        (Fin.snoc (Function.update e i h_val) g)) ≤ B) :
    let h_vec := Function.update e i h_val
    let m_vec : Fin (k + 1) → ℕ := Fin.snoc h_vec g
    let twoPt := Classical.choose cauchy_cluster_fusion
    let D_poly : ℕ := ((k + 1) * (k + 1) + 1) * (((∑ j : Fin k, h_vec j) + g) / 2)
    let c_theta (IJ : ∀ s : Fin (k + 1), StrictPart (m_vec s)) : F :=
      let I : ∀ j : Fin k, StrictPart (h_vec j) :=
        fun j => castPart (by simp [m_vec]) (IJ (Fin.castSucc j))
      let J : StrictPart g := castPart (by simp [m_vec]) (IJ (Fin.last k))
      ∑ E : StrictPart (e i),
        pfaffianList (cauchyPairEntry z) (cauchyVerts (updatePart I i E)) *
          (twoPt (e i) g h_val (castPart (by simp [h_vec]) (I i)) J E : F)
    (piTensorObj F (fun s => StrictPart (m_vec s)) c_theta).t ≠ 0 →
    P_ext.eval (piTensorObj F (fun s => StrictPart (m_vec s)) c_theta) ≤
      B + P_ext.scale * Real.log ((D_poly + 1 : ℕ) : ℝ) := by
  intro h_vec m_vec twoPt D_poly c_theta htheta_ne
  let H_sum : ℕ := (∑ j : Fin k, h_vec j) + g
  let S_other : ℕ := ∑ j ∈ Finset.univ.erase i, h_vec j
  have hclear : ∀ IJ : ∀ s : Fin (k + 1), StrictPart (m_vec s),
      ∃ P : Polynomial F,
        (∀ s : F, (∀ j : Fin k, s ≠ z j) →
          P.eval s = (∏ j : Fin k, (s - z j) ^ ((h_vec j + g) / 2)) *
            pfaffianList (cauchyPairEntry (Fin.snoc z s)) (cauchyVerts IJ)) ∧
        (P = 0 ∨ P.natDegree ≤ ∑ j : Fin k, (h_vec j + g) / 2) := by
    intro IJ
    obtain ⟨P, h1, h2, _⟩ := pfaffianList_rational_clear z (cauchyVerts IJ)
    have hsite : ∀ j : Fin k, siteSum (cauchyVerts IJ) j = h_vec j := fun j => by
      rw [siteSum_cauchyVerts]; simp [m_vec]
    have hlast : lastSum (cauchyVerts IJ) = g := by
      rw [lastSum_cauchyVerts]; simp [m_vec]
    have hQev : ∀ s, (Q_list z (cauchyVerts IJ)).eval s =
        ∏ j : Fin k, (s - z j) ^ ((h_vec j + g) / 2) := fun s => by
      rw [Q_list_eval]; exact Finset.prod_congr rfl fun j _ => by rw [hsite j, hlast]
    have hQdeg : (Q_list z (cauchyVerts IJ)).natDegree = ∑ j : Fin k, (h_vec j + g) / 2 := by
      rw [Q_list_natDegree]; exact Finset.sum_congr rfl fun j _ => by rw [hsite j, hlast]
    exact ⟨P, fun s hs => by rw [← hQev s]; exact h1 s hs, by rw [← hQdeg]; exact h2⟩
  let P_hg (IJ : ∀ s : Fin (k + 1), StrictPart (m_vec s)) : Polynomial F :=
    Classical.choose (hclear IJ)
  obtain ⟨ε_perm, Q_fus, P_fus, hε, hQ0, hQdeg, hfus⟩ :=
    cauchy_single_fusion z hz i h_vec g P_hg
      (fun IJ s hs => (Classical.choose_spec (hclear IJ)).1 s hs)
      (fun IJ => (Classical.choose_spec (hclear IJ)).2)
  have hε_sq : (ε_perm : F) * (ε_perm : F) = 1 := by
    rcases hε with rfl | rfl <;> norm_num
  obtain ⟨uQ, huQ⟩ : IsUnit (Q_fus : PowerSeries F) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero]
    simpa [Polynomial.coeff_zero_eq_eval_zero] using hQ0
  let uQinv : PowerSeries F := ((uQ⁻¹ : (PowerSeries F)ˣ) : PowerSeries F)
  have huQ_mul : uQinv * (Q_fus : PowerSeries F) = 1 := by
    rw [← huQ]; exact_mod_cast uQ.inv_mul
  let S_forb : Finset F := Finset.univ.image (fun j : Fin k => z j - z i)
  obtain ⟨w, L, _, hw_not, hLag⟩ := lagrange_coeff_decomp D_poly S_forb
  have hw_ne : ∀ (t : Fin (D_poly + 1)) (j : Fin k), z i + w t ≠ z j := by
    intro t j heq
    apply hw_not t
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, by linear_combination -heq⟩
  let n₀ : ℕ := (∑ j : Fin k, e j) / 2
  have hS_other_eq : S_other = ∑ j ∈ Finset.univ.erase i, e j :=
    Finset.sum_congr rfl fun j hj => by simp [h_vec, Finset.ne_of_mem_erase hj]
  have h2n0 : 2 * n₀ = S_other + e i := by
    rw [hS_other_eq, add_comm, Finset.add_sum_erase _ e (Finset.mem_univ i)]
    dsimp only [n₀]; omega
  let coeff_t (t : Fin (D_poly + 1)) : F :=
    (ε_perm : F) * (PowerSeries.coeff n₀ (uQinv * (L t : PowerSeries F)) *
      (Q_fus.eval (w t) * (w t) ^ (H_sum / 2)))
  have hcoe_sum : ∀ {α : Type} (s' : Finset α) (f' : α → Polynomial F),
      ((∑ a ∈ s', f' a : Polynomial F) : PowerSeries F) = ∑ a ∈ s', (f' a : PowerSeries F) := by
    intro α s' f'
    induction s' using Finset.induction_on with
    | empty => simp
    | insert a s' ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coe_add, ih]
  have hc_decomp : c_theta = fun IJ => ∑ t : Fin (D_poly + 1),
      coeff_t t * pfaffianList (cauchyPairEntry (Fin.snoc z (z i + w t))) (cauchyVerts IJ) := by
    funext IJ
    let I : ∀ j : Fin k, StrictPart (h_vec j) :=
      fun j => castPart (by simp [m_vec]) (IJ (Fin.castSucc j))
    let J : StrictPart g := castPart (by simp [m_vec]) (IJ (Fin.last k))
    have hsnoc_eq : snocPart I J = IJ := by
      funext s; refine Fin.lastCases ?_ ?_ s
      · apply Subtype.ext; rw [snocPart_last_val]
      · intro j; apply Subtype.ext; rw [snocPart_castSucc_val]
    have ⟨heval_w, hPS_eq, _, hdeg_fus⟩ := hfus I J
    rw [hsnoc_eq] at heval_w hPS_eq hdeg_fus
    have hdeg_le : (P_fus IJ).natDegree ≤ D_poly := by
      calc (P_fus IJ).natDegree ≤ Q_fus.natDegree + H_sum / 2 := hdeg_fus
        _ ≤ (k + 1) * (k + 1) * (H_sum / 2) + H_sum / 2 := Nat.add_le_add_right hQdeg _
        _ = D_poly := by dsimp only [D_poly, H_sum]; ring
    have hP_lag := hLag (P_fus IJ) hdeg_le
    let S_I : PowerSeries F := PowerSeries.mk (fun n : ℕ =>
      if _h2n : S_other ≤ 2 * n then
        let e_i := 2 * n - S_other
        (ε_perm : F) * ∑ E : StrictPart e_i,
          pfaffianList (cauchyPairEntry z) (cauchyVerts (updatePart I i E)) *
            (twoPt e_i g (h_vec i) (I i) J E : F)
      else 0)
    have hSI_eq : S_I = uQinv * (P_fus IJ : PowerSeries F) := by
      rw [hPS_eq, ← mul_assoc, huQ_mul, one_mul]
    have hSI_n0 : PowerSeries.coeff n₀ S_I = (ε_perm : F) * c_theta IJ := by
      have hle : S_other ≤ 2 * n₀ := by omega
      have hsub : 2 * n₀ - S_other = e i := by omega
      simp only [S_I, PowerSeries.coeff_mk, dif_pos hle]
      congr 1
      have hcast_sum : ∀ (a b : ℕ) (hab : a = b) (c₁ c₂ : ℕ) (hc : c₁ = c₂) (X : StrictPart c₁),
          (∑ E : StrictPart a,
            pfaffianList (cauchyPairEntry z) (cauchyVerts (updatePart I i E)) *
              (twoPt a g c₁ X J E : F)) =
          ∑ E : StrictPart b,
            pfaffianList (cauchyPairEntry z) (cauchyVerts (updatePart I i E)) *
              (twoPt b g c₂ (castPart hc X) J E : F) := by
        rintro _ _ rfl _ _ rfl X; rfl
      exact hcast_sum (2 * n₀ - S_other) (e i) hsub (h_vec i) h_val (by simp [h_vec]) (I i)
    have hRHS_n0 : PowerSeries.coeff n₀ (uQinv * (P_fus IJ : PowerSeries F)) =
        ∑ t : Fin (D_poly + 1),
          (PowerSeries.coeff n₀ (uQinv * (L t : PowerSeries F)) *
            (Q_fus.eval (w t) * (w t) ^ (H_sum / 2))) *
          pfaffianList (cauchyPairEntry (Fin.snoc z (z i + w t))) (cauchyVerts IJ) := by
      rw [hP_lag, hcoe_sum, Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Polynomial.coe_mul, Polynomial.coe_C, ← mul_assoc, mul_comm uQinv _, mul_assoc,
        PowerSeries.coeff_C_mul, (heval_w (w t) (hw_ne t)).2]
      ring
    have hmul_eps := congrArg (fun x => (ε_perm : F) * x) (hSI_n0.symm.trans (by rw [hSI_eq, hRHS_n0]))
    rw [← mul_assoc, hε_sq, one_mul, Finset.mul_sum] at hmul_eps
    rw [hmul_eps]
    refine Finset.sum_congr rfl fun t _ => ?_
    dsimp only [coeff_t]; ring
  have hsb := price_eval_piTensorObj_sum_bound P_ext (fun s => StrictPart (m_vec s))
    (Nat.succ_pos D_poly)
    (fun t IJ => coeff_t t * pfaffianList (cauchyPairEntry (Fin.snoc z (z i + w t))) (cauchyVerts IJ))
    B (hc_decomp ▸ htheta_ne) fun t ht_ne => by
      have hct_ne : coeff_t t ≠ 0 := by
        intro h0; apply ht_ne; rw [piTensorObj_t_eq_zero_iff]; intro IJ; simp [h0]
      have hiso1 := piTensorObj_smul_iso (by omega : 0 < k + 1) (fun s => StrictPart (m_vec s))
        (fun IJ => pfaffianList (cauchyPairEntry (Fin.snoc z (z i + w t))) (cauchyVerts IJ)) hct_ne
      have hiso2 := (cauchyTensorObj_equiv_piTensorObj (Fin.snoc z (z i + w t)) m_vec).symm.toIsomorphic
      have hiso := MME.TensorObj.Isomorphic.trans hiso1 hiso2
      have hcauchy_ne := restrict_nonzero hiso.1 ht_ne
      rw [(price_eval_congr_iso P_ext hiso ht_ne).2]
      exact hP_bd (z i + w t) (hw_ne t) hcauchy_ne
  rwa [← hc_decomp] at hsb

/-- Right-inversion of `cauchy_cluster_fusion (2)` bounding `P_ext.dist (Fin.castSucc i) (Fin.last k)`
by comparing `C(e; z) ⊗ E_{x_i y}(dim V_g)` against `∑_{h ≤ M} Θ_h ∘_i Φ_h`. -/
private lemma dist_ext_upper_bound {F : Type} [Field F]
    {k : ℕ} (hk : 1 < k) (H : ScalePrice F k hk)
    (P_ext : Price F (k + 1) (by omega)) (hExt : Price.Extends (some H) P_ext)
    (z : Fin k → F) (e : Fin k → ℕ) (he_ne : (cauchyTensorObj F z e).t ≠ 0)
    (i : Fin k) (g : ℕ) (hg_dim : 0 < strictPartDim g) (B_max : ℝ)
    (hTheta_bd : ∀ h_val : Fin (e i + g + Nat.sqrt (4 * e i * g) + Nat.sqrt (e i) + Nat.sqrt g + 1),
      let h_vec := Function.update e i h_val.1
      let m_vec : Fin (k + 1) → ℕ := Fin.snoc h_vec g
      let twoPt := Classical.choose cauchy_cluster_fusion
      let c_theta (IJ : ∀ s : Fin (k + 1), StrictPart (m_vec s)) : F :=
        let I : ∀ j : Fin k, StrictPart (h_vec j) :=
          fun j => castPart (by simp [m_vec]) (IJ (Fin.castSucc j))
        let J : StrictPart g := castPart (by simp [m_vec]) (IJ (Fin.last k))
        ∑ E : StrictPart (e i),
          pfaffianList (cauchyPairEntry z) (cauchyVerts (updatePart I i E)) *
            (twoPt (e i) g h_val.1 (castPart (by simp [h_vec]) (I i)) J E : F)
      (piTensorObj F (fun s => StrictPart (m_vec s)) c_theta).t ≠ 0 →
      P_ext.eval (piTensorObj F (fun s => StrictPart (m_vec s)) c_theta) ≤ B_max) :
    let M : ℕ := e i + g + Nat.sqrt (4 * e i * g) + Nat.sqrt (e i) + Nat.sqrt g
    Price.eval (some H) (cauchyTensorObj F z e) +
      P_ext.dist (Fin.castSucc i) (Fin.last k) * Real.log (strictPartDim g : ℝ) ≤
      B_max + P_ext.scale * Real.log ((M + 1 : ℕ) : ℝ) := by
  intro M
  let twoPt := Classical.choose cauchy_cluster_fusion
  have hsurj := (Classical.choose_spec cauchy_cluster_fusion).2 (e i) g
  let c_right (A : StrictPart (e i)) (B : StrictPart g) : ∀ h : Fin (M + 1), StrictPart h.1 → ℤ :=
    Classical.choose (hsurj A B)
  have hc_right : ∀ (A A' : StrictPart (e i)) (B B' : StrictPart g),
      ∑ h : Fin (M + 1), ∑ Hp : StrictPart h.1,
        (c_right A B h Hp : F) * (twoPt (e i) g h.1 Hp B' A' : F) =
        if A' = A ∧ B' = B then (1 : F) else 0 := by
    intro A A' B B'
    have hZ := Classical.choose_spec (hsurj A B) A' B'
    have hcast := congrArg (Int.cast (R := F)) hZ
    push_cast at hcast
    rw [hcast]
  -- Represent `relabelObj F Fin.castSucc T_pi ⊗ edgeObj (Fin.castSucc i) (Fin.last k) (strictPartDim g)`
  let T_pi := piTensorObj F (fun j : Fin k => StrictPart (e j))
    (fun I => pfaffianList (cauchyPairEntry z) (cauchyVerts I))
  have hTpi_eq : TensorLinEquiv (cauchyTensorObj F z e) T_pi :=
    cauchyTensorObj_equiv_piTensorObj z e
  have hTpi_ne : T_pi.t ≠ 0 := hTpi_eq.nonzero_iff.mp he_ne
  let T_rel := relabelObj F Fin.castSucc T_pi
  let E_ig := edgeObj F (k + 1) (Fin.castSucc i) (Fin.last k) (strictPartDim g)
  let α_rel (s : Fin (k + 1)) : Type := ∀ j : { j : Fin k // Fin.castSucc j = s }, StrictPart (e j.1)
  let c_rel (idx : ∀ s : Fin (k + 1), α_rel s) : F :=
    pfaffianList (cauchyPairEntry z) (cauchyVerts (fun j => idx (Fin.castSucc j) ⟨j, rfl⟩))
  have hrel_eq : TensorLinEquiv T_rel (piTensorObj F α_rel c_rel) :=
    relabelObj_piTensorObj_equiv Fin.castSucc _ _
  let α_edge (s : Fin (k + 1)) : Type :=
    Fin (if s = Fin.castSucc i ∨ s = Fin.last k then strictPartDim g else 1)
  let c_edge (idx : ∀ s : Fin (k + 1), α_edge s) : F :=
    if (idx (Fin.castSucc i)).1 = (idx (Fin.last k)).1 then 1 else 0
  have hedge_eq : TensorLinEquiv E_ig (piTensorObj F α_edge c_edge) :=
    edgeObj_equiv_piTensorObj F (Fin.castSucc_ne_last i) (strictPartDim g)
  let α_kron (s : Fin (k + 1)) : Type := α_rel s × α_edge s
  let c_kron (idx : ∀ s : Fin (k + 1), α_kron s) : F :=
    c_rel (fun s => (idx s).1) * c_edge (fun s => (idx s).2)
  have hkron_eq : TensorLinEquiv (T_rel.kron E_ig) (piTensorObj F α_kron c_kron) :=
    (hrel_eq.kron hedge_eq).trans (kron_piTensorObj_equiv α_rel α_edge c_rel c_edge)
  have hTrel_ne : T_rel.t ≠ 0 := by
    rw [hrel_eq.nonzero_iff, piTensorObj_t_ne_zero_iff]
    obtain ⟨I₀, hI₀⟩ := (piTensorObj_t_ne_zero_iff _ _).mp hTpi_ne
    refine ⟨fun s j => I₀ j.1, hI₀⟩
  have hEig_ne : E_ig.t ≠ 0 := by
    rw [hedge_eq.nonzero_iff, piTensorObj_t_ne_zero_iff]
    refine ⟨fun s => ⟨0, by split_ifs <;> omega⟩, by simp [c_edge]⟩
  have hkron_ne : (T_rel.kron E_ig).t ≠ 0 := kron_ne_zero hTrel_ne hEig_ne
  have hckron_ne : (piTensorObj F α_kron c_kron).t ≠ 0 := hkron_eq.nonzero_iff.mp hkron_ne
  -- For each `h : Fin (M + 1)`, define the restricted tensor `c_h h` on `α_kron`
  let eqG : Fin (strictPartDim g) ≃ StrictPart g := (Fintype.equivFin (StrictPart g)).symm
  let getG_i (u : α_kron (Fin.castSucc i)) : StrictPart g :=
    eqG ⟨u.2.1, by have h := u.2.2; simp only [true_or, ↓reduceIte] at h; exact h⟩
  let getG_l (u : α_kron (Fin.last k)) : StrictPart g :=
    eqG ⟨u.2.1, by have h := u.2.2; simp only [or_true, ↓reduceIte] at h; exact h⟩
  let c_h (h : Fin (M + 1)) (u : ∀ s : Fin (k + 1), α_kron s) : F :=
    let I_u : ∀ j : Fin k, StrictPart (e j) := fun j => (u (Fin.castSucc j)).1 ⟨j, rfl⟩
    let B_i : StrictPart g := getG_i (u (Fin.castSucc i))
    let B_l : StrictPart g := getG_l (u (Fin.last k))
    ∑ E : StrictPart (e i),
      pfaffianList (cauchyPairEntry z) (cauchyVerts (updatePart I_u i E)) *
        ∑ Hp : StrictPart h.1,
          (c_right (I_u i) B_i h Hp : F) * (twoPt (e i) g h.1 Hp B_l E : F)
  have hsum_ch : c_kron = fun u => ∑ h : Fin (M + 1), c_h h u := by
    funext u
    let I_u : ∀ j : Fin k, StrictPart (e j) := fun j => (u (Fin.castSucc j)).1 ⟨j, rfl⟩
    let B_i : StrictPart g := getG_i (u (Fin.castSucc i))
    let B_l : StrictPart g := getG_l (u (Fin.last k))
    have hsw : (∑ h : Fin (M + 1), c_h h u) =
        ∑ E : StrictPart (e i),
          pfaffianList (cauchyPairEntry z) (cauchyVerts (updatePart I_u i E)) *
            ∑ h : Fin (M + 1), ∑ Hp : StrictPart h.1,
              (c_right (I_u i) B_i h Hp : F) * (twoPt (e i) g h.1 Hp B_l E : F) := by
      dsimp only [c_h]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun E _ => (Finset.mul_sum _ _ _).symm
    rw [hsw]
    have hsimp : (∑ E : StrictPart (e i),
        pfaffianList (cauchyPairEntry z) (cauchyVerts (updatePart I_u i E)) *
          ∑ h : Fin (M + 1), ∑ Hp : StrictPart h.1,
            (c_right (I_u i) B_i h Hp : F) * (twoPt (e i) g h.1 Hp B_l E : F)) =
        pfaffianList (cauchyPairEntry z) (cauchyVerts I_u) * (if B_l = B_i then 1 else 0) := by
      simp_rw [hc_right (I_u i) _ B_i B_l]
      rw [Finset.sum_eq_single (I_u i)]
      · have hverts_eq : cauchyVerts (updatePart I_u i (I_u i)) = cauchyVerts I_u := by
          show (List.finRange k).flatMap _ = (List.finRange k).flatMap _
          congr 1; funext j; congr 1; congr 1
          by_cases hj : j = i
          · subst hj; simp [updatePart]
          · simp [updatePart, hj]
        rw [hverts_eq]; simp
      · intro E _ hE; simp [hE]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsimp]
    dsimp only [c_kron, c_rel, c_edge]
    congr 1
    have hiff : (u (Fin.castSucc i)).2.1 = (u (Fin.last k)).2.1 ↔ B_l = B_i := by
      constructor
      · intro heq; dsimp only [B_l, B_i, getG_l, getG_i]; congr 1; exact Fin.ext heq.symm
      · intro heq; have h1 := congrArg Fin.val (eqG.injective heq); exact h1.symm
    by_cases hcond : (u (Fin.castSucc i)).2.1 = (u (Fin.last k)).2.1
    · rw [if_pos hcond, if_pos (hiff.mp hcond)]
    · rw [if_neg hcond, if_neg (mt hiff.mpr hcond)]
  have hch_le : ∀ h : Fin (M + 1), (piTensorObj F α_kron (c_h h)).t ≠ 0 →
      P_ext.eval (piTensorObj F α_kron (c_h h)) ≤ B_max := by
    intro h hh_ne
    let h_vec := Function.update e i h.1
    let m_vec : Fin (k + 1) → ℕ := Fin.snoc h_vec g
    let c_theta (IJ : ∀ s : Fin (k + 1), StrictPart (m_vec s)) : F :=
      let I : ∀ j : Fin k, StrictPart (h_vec j) :=
        fun j => castPart (by simp [m_vec]) (IJ (Fin.castSucc j))
      let J : StrictPart g := castPart (by simp [m_vec]) (IJ (Fin.last k))
      ∑ E : StrictPart (e i),
        pfaffianList (cauchyPairEntry z) (cauchyVerts (updatePart I i E)) *
          (twoPt (e i) g h.1 (castPart (by simp [h_vec]) (I i)) J E : F)
    let M_mat : ∀ s : Fin (k + 1), StrictPart (m_vec s) → α_kron s → F := fun s v u =>
      if hsi : s = Fin.castSucc i then
        let u' : α_kron (Fin.castSucc i) := hsi ▸ u
        (c_right (u'.1 ⟨i, rfl⟩) (getG_i u') h
          (castPart (by subst hsi; simp [m_vec, h_vec]) v) : F)
      else if hsl : s = Fin.last k then
        let u' : α_kron (Fin.last k) := hsl ▸ u
        if (castPart (by subst hsl; simp [m_vec]) v) = getG_l u' then 1 else 0
      else
        let j : Fin k := ⟨s.1, by have := s.2; have : s.1 ≠ k := fun heq => hsl (Fin.ext heq); omega⟩
        if v.1 = (u.1 ⟨j, Fin.ext rfl⟩).1 then 1 else 0
    have hrest : MME.TensorObj.Restrict (piTensorObj F α_kron (c_h h))
        (piTensorObj F (fun s => StrictPart (m_vec s)) c_theta) := by
      apply piTensorObj_restrict_of_matrices α_kron (fun s => StrictPart (m_vec s)) (c_h h) c_theta M_mat
      intro u
      let I_u : ∀ j : Fin k, StrictPart (e j) := fun j => (u (Fin.castSucc j)).1 ⟨j, rfl⟩
      let B_i : StrictPart g := getG_i (u (Fin.castSucc i))
      let B_l : StrictPart g := getG_l (u (Fin.last k))
      let mkIJ (Hp : StrictPart h.1) : ∀ s : Fin (k + 1), StrictPart (m_vec s) :=
        Fin.lastCases (motive := fun s => StrictPart (m_vec s))
          (castPart (by simp [m_vec]) B_l)
          (fun j => if hj : j = i then castPart (by subst hj; simp [m_vec, h_vec]) Hp
            else castPart (by simp [m_vec, h_vec, hj]) (I_u j))
      have hmkIJ_inj : Function.Injective mkIJ := by
        intro H₁ H₂ heq; apply Subtype.ext
        have := congrArg Subtype.val (congrFun heq (Fin.castSucc i))
        simpa [mkIJ] using this
      symm
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image mkIJ))]
      · rw [Finset.sum_image (fun a _ b _ h' => hmkIJ_inj h')]
        have hLHS_sw : c_h h u = ∑ Hp : StrictPart h.1,
            (∑ E : StrictPart (e i),
              pfaffianList (cauchyPairEntry z) (cauchyVerts (updatePart I_u i E)) *
                (twoPt (e i) g h.1 Hp B_l E : F)) *
            (c_right (I_u i) B_i h Hp : F) := by
          dsimp only [c_h]
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun Hp _ => ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun E _ => by ring
        rw [hLHS_sw]
        refine Finset.sum_congr rfl fun Hp _ => ?_
        have hprod_M : (∏ s : Fin (k + 1), M_mat s (mkIJ Hp s) (u s)) =
            (c_right (I_u i) B_i h Hp : F) := by
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (Fin.castSucc i))]
          have her_one : (∏ s ∈ Finset.univ.erase (Fin.castSucc i), M_mat s (mkIJ Hp s) (u s)) = 1 := by
            refine Finset.prod_eq_one fun s hs => ?_
            have hsi := Finset.ne_of_mem_erase hs
            revert hsi
            refine Fin.lastCases ?_ ?_ s
            · intro _
              dsimp only [M_mat]
              rw [dif_neg (Fin.castSucc_ne_last i).symm, dif_pos rfl]
              have hval : castPart (by simp [m_vec]) (mkIJ Hp (Fin.last k)) = getG_l (u (Fin.last k)) := by
                apply Subtype.ext; simp [mkIJ, B_l]
              rw [hval, if_pos rfl]
            · intro j hsi
              have hji : j ≠ i := fun h' => hsi (congrArg Fin.castSucc h')
              dsimp only [M_mat]
              rw [dif_neg hsi, dif_neg (Fin.castSucc_ne_last j)]
              simp [mkIJ, hji, I_u]
          rw [her_one, mul_one]
          simp only [M_mat, dif_pos rfl]
          congr 1
          have hv : castPart (by simp [m_vec, h_vec]) (mkIJ Hp (Fin.castSucc i)) = Hp := by
            apply Subtype.ext; simp [mkIJ]
          rw [hv]
        have hcth_eq : c_theta (mkIJ Hp) =
            ∑ E : StrictPart (e i),
              pfaffianList (cauchyPairEntry z) (cauchyVerts (updatePart I_u i E)) *
                (twoPt (e i) g h.1 Hp B_l E : F) := by
          dsimp only [c_theta]
          refine Finset.sum_congr rfl fun E _ => ?_
          have hverts : cauchyVerts (updatePart (fun j => (castPart (by simp [m_vec]) (mkIJ Hp (Fin.castSucc j)) : StrictPart (h_vec j))) i E) =
              cauchyVerts (updatePart I_u i E) := by
            unfold cauchyVerts
            refine congrArg (fun f : Fin k → List (Fin k × ℕ) => (List.finRange k).flatMap f) (funext fun j => ?_)
            have hset : (updatePart (fun j => (castPart (by simp [m_vec]) (mkIJ Hp (Fin.castSucc j)) : StrictPart (h_vec j))) i E j).1 =
                (updatePart I_u i E j).1 := by
              by_cases hj : j = i
              · subst hj; simp [updatePart]
              · simp [updatePart, mkIJ, hj]
            rw [hset]
          have hHi : castPart (by simp [h_vec]) ((castPart (by simp [m_vec]) (mkIJ Hp (Fin.castSucc i)) : StrictPart (h_vec i))) = Hp := by
            apply Subtype.ext; simp [mkIJ]
          have hJ : castPart (by simp [m_vec]) (mkIJ Hp (Fin.last k)) = B_l := by
            apply Subtype.ext; simp [mkIJ]
          rw [hverts, hHi, hJ]
        rw [hprod_M, hcth_eq]
      · intro IJ _ hnot
        by_contra hnz; apply hnot; rw [Finset.mem_image]
        have hlast_eq : (IJ (Fin.last k)).1 = B_l.1 := by
          by_contra hne; apply hnz
          have hM : M_mat (Fin.last k) (IJ (Fin.last k)) (u (Fin.last k)) = 0 := by
            dsimp only [M_mat]
            rw [dif_neg (Fin.castSucc_ne_last i).symm, dif_pos rfl]
            rw [if_neg]; intro heq; exact hne (congrArg Subtype.val heq)
          rw [Finset.prod_eq_zero (Finset.mem_univ (Fin.last k)) hM, mul_zero]
        have hother_eq : ∀ j : Fin k, j ≠ i → (IJ (Fin.castSucc j)).1 = (I_u j).1 := by
          intro j hji; by_contra hne; apply hnz
          have hsi : Fin.castSucc j ≠ Fin.castSucc i := fun h' => hji (Fin.castSucc_inj.mp h')
          have hM : M_mat (Fin.castSucc j) (IJ (Fin.castSucc j)) (u (Fin.castSucc j)) = 0 := by
            dsimp only [M_mat]
            rw [dif_neg hsi, dif_neg (Fin.castSucc_ne_last j)]
            rw [if_neg]; simpa [I_u] using hne
          rw [Finset.prod_eq_zero (Finset.mem_univ (Fin.castSucc j)) hM, mul_zero]
        refine ⟨castPart (by simp [m_vec, h_vec]) (IJ (Fin.castSucc i)), Finset.mem_univ _, ?_⟩
        funext s; refine Fin.lastCases ?_ ?_ s
        · apply Subtype.ext; simp [mkIJ, hlast_eq]
        · intro j; apply Subtype.ext
          by_cases hj : j = i
          · subst hj; simp [mkIJ]
          · simp [mkIJ, hj, hother_eq j hj]
    have hth_ne := restrict_nonzero hrest hh_ne
    exact le_trans (price_eval_mono P_ext hrest hh_ne) (hTheta_bd h hth_ne)
  have hsb := price_eval_piTensorObj_sum_bound P_ext α_kron (Nat.succ_pos M) c_h B_max
    (hsum_ch ▸ hckron_ne) hch_le
  have hcast_fn : (Fin.castSucc : Fin k → Fin (k + 1)) = Fin.castAdd 1 := funext fun _ => Fin.ext rfl
  have hTrel_eq : T_rel = relabelObj F (Fin.castAdd 1) T_pi := by
    dsimp only [T_rel]; rw [hcast_fn]
  rw [← hsum_ch, ← (price_eval_congr_iso P_ext hkron_eq.toIsomorphic hkron_ne).2,
    price_eval_kron P_ext hTrel_ne hEig_ne,
    hTrel_eq, hExt T_pi hTpi_ne,
    ← (price_eval_congr_iso (some H) hTpi_eq.toIsomorphic he_ne).2,
    price_eval_edge P_ext (Fin.castSucc i) (Fin.last k) hg_dim] at hsb
  exact hsb

/-- Maximizer `e` of the penalized Cauchy score at scale `N`, with universal shipping upper bound
and uniform quadratic control on `w_N(e_i)`. -/
private lemma max_score_exists {F : Type} [Field F]
    {k : ℕ} (hk : 1 < k) (X : SpectralSpace F) (x : Fin k → X.carrier)
    (a : Fin k → ℝ) (o : X.carrier) (z : Fin k → F) (N : ℕ) (hN : 1 ≤ N)
    (ha_pos : ∀ i : Fin k, 0 < a i) :
    let r (i : Fin k) : ℝ := dist o (x i)
    let lam (i : Fin k) : ℝ := 1 / (2 * a i)
    let E : ℝ := (1 / 2) * ∑ i : Fin k, a i * r i ^ 2
    let score (h : Fin k → ℕ) : ℝ :=
      (X.price hk x).eval (cauchyTensorObj F z h) / (N : ℝ) -
        ∑ i : Fin k, lam i * normWidth N (h i) ^ 2
    (∀ h : Fin k → ℕ, (cauchyTensorObj F z h).t ≠ 0 →
      score h ≤ E - ∑ i : Fin k, lam i * (normWidth N (h i) - a i * r i) ^ 2) ∧
    (∃ e : Fin k → ℕ,
      (cauchyTensorObj F z e).t ≠ 0 ∧
      0 ≤ score e ∧
      score e ≤ E ∧
      (∀ h : Fin k → ℕ, (cauchyTensorObj F z h).t ≠ 0 → score h ≤ score e)) := by
  intro r lam E score
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hship : ∀ h : Fin k → ℕ, (cauchyTensorObj F z h).t ≠ 0 →
      score h ≤ E - ∑ i : Fin k, lam i * (normWidth N (h i) - a i * r i) ^ 2 := by
    intro h hh_ne
    have hiso := cauchyTensorObj_equiv_piTensorObj z h
    have hpi_ne := hiso.nonzero_iff.mp hh_ne
    have h1 := shipping_bound_piTensorObj hk X x o (fun i => StrictPart (h i))
      (fun I => pfaffianList (cauchyPairEntry z) (cauchyVerts I)) hpi_ne
    rw [← (price_eval_congr_iso (X.price hk x) hiso.toIsomorphic hh_ne).2] at h1
    have h2 : (X.price hk x).eval (cauchyTensorObj F z h) / (N : ℝ) ≤
        ∑ i : Fin k, r i * normWidth N (h i) := by
      rw [div_le_iff₀ hNpos, Finset.sum_mul]
      refine le_trans h1 (Finset.sum_le_sum fun i _ => ?_)
      have hdim := lambda_dim_growth.1 (h i)
      have hcard : (Fintype.card (StrictPart (h i)) : ℝ) = (strictPartDim (h i) : ℝ) := rfl
      rw [hcard]
      have hw : normWidth N (h i) * (N : ℝ) = lambdaConst * Real.sqrt ((h i : ℝ) / 2) := by
        unfold normWidth; exact div_mul_cancel₀ _ (ne_of_gt hNpos)
      rw [mul_assoc, hw]
      exact mul_le_mul_of_nonneg_left hdim dist_nonneg
    have hquad : (∑ i : Fin k, r i * normWidth N (h i)) -
        (∑ i : Fin k, lam i * normWidth N (h i) ^ 2) =
        E - ∑ i : Fin k, lam i * (normWidth N (h i) - a i * r i) ^ 2 := by
      dsimp only [E, lam]
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hai : a i ≠ 0 := ne_of_gt (ha_pos i)
      field_simp; ring
    dsimp only [score]; linarith
  refine ⟨hship, ?_⟩
  have hE_nn : 0 ≤ E := mul_nonneg (by norm_num)
    (Finset.sum_nonneg fun i _ => mul_nonneg (le_of_lt (ha_pos i)) (sq_nonneg _))
  -- Any `h` with `score h ≥ 0` satisfies `w_N(h i) ≤ U_bd`, hence `h i ≤ M_cut`.
  let U_bd (i : Fin k) : ℝ := a i * r i + Real.sqrt (2 * a i * E) + 1
  let M_cut : ℕ :=
    Finset.univ.sup (fun i : Fin k => Nat.ceil (2 * ((N : ℝ) * U_bd i / lambdaConst) ^ 2))
  let S_cand : Finset (Fin k → Fin (M_cut + 1)) :=
    Finset.univ.filter (fun h => (cauchyTensorObj F z (fun i => (h i).1)).t ≠ 0)
  have hzero_in : (fun _ : Fin k => (⟨0, Nat.succ_pos M_cut⟩ : Fin (M_cut + 1))) ∈ S_cand := by
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, (cauchy_zero_nonzero_and_price (X.price hk x) z).1⟩
  obtain ⟨e_fin, he_mem, he_max⟩ :=
    Finset.exists_max_image S_cand (fun h => score (fun i => (h i).1)) ⟨_, hzero_in⟩
  let e : Fin k → ℕ := fun i => (e_fin i).1
  have he_ne : (cauchyTensorObj F z e).t ≠ 0 := (Finset.mem_filter.mp he_mem).2
  have hscore0 : score (fun _ => 0) = 0 := by
    dsimp only [score]
    rw [(cauchy_zero_nonzero_and_price (X.price hk x) z).2, zero_div, zero_sub]
    have h0 : ∑ i : Fin k, lam i * normWidth N 0 ^ 2 = 0 :=
      Finset.sum_eq_zero fun i _ => by simp [normWidth]
    rw [h0, neg_zero]
  have he_ge0 : 0 ≤ score e := by
    have := he_max _ hzero_in
    simpa [e, hscore0] using this
  have he_leE : score e ≤ E := by
    have h1 := hship e he_ne
    have h2 : 0 ≤ ∑ i : Fin k, lam i * (normWidth N (e i) - a i * r i) ^ 2 :=
      Finset.sum_nonneg fun i _ => mul_nonneg (by have := ha_pos i; positivity) (sq_nonneg _)
    linarith
  refine ⟨e, he_ne, he_ge0, he_leE, fun h hh_ne => ?_⟩
  by_cases hneg : score h < 0
  · linarith
  · push Not at hneg
    have hle_cut : ∀ i : Fin k, h i ≤ M_cut := by
      intro i
      have h1 := hship h hh_ne
      have hsingle : lam i * (normWidth N (h i) - a i * r i) ^ 2 ≤ E := by
        have hle_sum : lam i * (normWidth N (h i) - a i * r i) ^ 2 ≤
            ∑ j : Fin k, lam j * (normWidth N (h j) - a j * r j) ^ 2 :=
          Finset.single_le_sum (f := fun j => lam j * (normWidth N (h j) - a j * r j) ^ 2)
            (fun j _ => mul_nonneg (by have := ha_pos j; positivity) (sq_nonneg _)) (Finset.mem_univ i)
        linarith
      have hsq : (normWidth N (h i) - a i * r i) ^ 2 ≤ 2 * a i * E := by
        have h2a : 0 < 2 * a i := by have := ha_pos i; linarith
        have := mul_le_mul_of_nonneg_left hsingle (le_of_lt h2a)
        dsimp only [lam] at this
        have hcancel : 2 * a i * (1 / (2 * a i) * (normWidth N (h i) - a i * r i) ^ 2) =
            (normWidth N (h i) - a i * r i) ^ 2 := by
          have hai : a i ≠ 0 := ne_of_gt (ha_pos i); field_simp
        linarith
      have hdiff : normWidth N (h i) - a i * r i ≤ Real.sqrt (2 * a i * E) := by
        calc normWidth N (h i) - a i * r i ≤ |normWidth N (h i) - a i * r i| := le_abs_self _
          _ = Real.sqrt ((normWidth N (h i) - a i * r i) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
          _ ≤ Real.sqrt (2 * a i * E) := Real.sqrt_le_sqrt hsq
      have hw_le : normWidth N (h i) ≤ U_bd i := by dsimp only [U_bd]; linarith
      have hlam_pos : 0 < lambdaConst := by unfold lambdaConst; positivity
      have hsqrt_le : Real.sqrt ((h i : ℝ) / 2) ≤ (N : ℝ) * U_bd i / lambdaConst := by
        unfold normWidth at hw_le
        rw [div_le_iff₀ hNpos] at hw_le
        rw [le_div_iff₀ hlam_pos]; linarith
      have hdiv_le : (h i : ℝ) / 2 ≤ ((N : ℝ) * U_bd i / lambdaConst) ^ 2 := by
        calc (h i : ℝ) / 2 = Real.sqrt ((h i : ℝ) / 2) ^ 2 := (Real.sq_sqrt (by positivity)).symm
          _ ≤ ((N : ℝ) * U_bd i / lambdaConst) ^ 2 :=
            pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
      have hhi_le : (h i : ℝ) ≤ 2 * ((N : ℝ) * U_bd i / lambdaConst) ^ 2 := by linarith
      have hceil : h i ≤ Nat.ceil (2 * ((N : ℝ) * U_bd i / lambdaConst) ^ 2) :=
        Nat.le_ceil _ |> fun hc => by exact_mod_cast le_trans hhi_le hc
      exact le_trans hceil (Finset.le_sup (f := fun j => Nat.ceil (2 * ((N : ℝ) * U_bd j / lambdaConst) ^ 2))
        (Finset.mem_univ i))
    let h_fin : Fin k → Fin (M_cut + 1) := fun i => ⟨h i, Nat.lt_succ_of_le (hle_cut i)⟩
    have hh_mem : h_fin ∈ S_cand := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh_ne⟩
    exact he_max h_fin hh_mem

/-- Uniform width and index bounds for any Cauchy tensor with nonnegative penalized score. -/
private lemma QN_width_and_e_bound {F : Type} [Field F]
    {k : ℕ} (hk : 1 < k) (X : SpectralSpace F) (x : Fin k → X.carrier)
    (Δ₀ a_min a_max : ℝ) (hΔ : 0 ≤ Δ₀) (ha_min : 0 < a_min) (ha_le : a_min ≤ a_max)
    (hx : ∀ i j : Fin k, dist (x i) (x j) ≤ Δ₀)
    (a : Fin k → ℝ) (ha : ∀ i : Fin k, a_min ≤ a i ∧ a i ≤ a_max)
    (o : X.carrier)
    (ho : ∀ z : X.carrier, ∑ i : Fin k, a i * dist o (x i) ^ 2 ≤
      ∑ i : Fin k, a i * dist z (x i) ^ 2)
    (z : Fin k → F) (N : ℕ) (hN : 1 ≤ N) (e : Fin k → ℕ)
    (he_ne : (cauchyTensorObj F z e).t ≠ 0)
    (hsc_nn : 0 ≤ (X.price hk x).eval (cauchyTensorObj F z e) / (N : ℝ) -
      ∑ i : Fin k, (1 / (2 * a i)) * normWidth N (e i) ^ 2) :
    let U_bd : ℝ := 2 * a_max * Real.sqrt (k : ℝ) * Δ₀ + 1
    let R₀ : ℕ := Nat.ceil (2 * (U_bd / lambdaConst) ^ 2) + 1
    (1 / 2) * ∑ i : Fin k, a i * dist o (x i) ^ 2 ≤ (1 / 2) * (k : ℝ) * a_max * Δ₀ ^ 2 ∧
    (∀ i : Fin k, a i * dist o (x i) ≤ U_bd) ∧
    (∀ i : Fin k, normWidth N (e i) ≤ U_bd) ∧
    (∀ i : Fin k, e i ≤ R₀ * N ^ 2) := by
  intro U_bd R₀
  have hlam_pos : 0 < lambdaConst := by unfold lambdaConst; positivity
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have ha_max_pos : 0 < a_max := lt_of_lt_of_le ha_min ha_le
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have ha_pos : ∀ i : Fin k, 0 < a i := fun i => lt_of_lt_of_le ha_min (ha i).1
  have hE_le : (1 / 2) * ∑ i : Fin k, a i * dist o (x i) ^ 2 ≤ (1 / 2) * (k : ℝ) * a_max * Δ₀ ^ 2 := by
    have h0 := ho (x ⟨0, by omega⟩)
    have h1 : ∑ i : Fin k, a i * dist (x ⟨0, by omega⟩) (x i) ^ 2 ≤ (k : ℝ) * a_max * Δ₀ ^ 2 := by
      calc ∑ i : Fin k, a i * dist (x ⟨0, by omega⟩) (x i) ^ 2
          ≤ ∑ _i : Fin k, a_max * Δ₀ ^ 2 := Finset.sum_le_sum fun i _ =>
            mul_le_mul (ha i).2 (pow_le_pow_left₀ dist_nonneg (hx _ i) 2) (sq_nonneg _) (le_of_lt ha_max_pos)
        _ = (k : ℝ) * a_max * Δ₀ ^ 2 := by simp [mul_assoc]
    linarith
  have hsqk : (a_max * Real.sqrt (k : ℝ) * Δ₀) ^ 2 = a_max ^ 2 * (k : ℝ) * Δ₀ ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (le_of_lt hk_pos)]
  have har_le : ∀ i : Fin k, a i * dist o (x i) ≤ a_max * Real.sqrt (k : ℝ) * Δ₀ := by
    intro i
    have hsingle : a i * dist o (x i) ^ 2 ≤ ∑ j : Fin k, a j * dist o (x j) ^ 2 :=
      Finset.single_le_sum (f := fun j => a j * dist o (x j) ^ 2)
        (fun j _ => mul_nonneg (le_of_lt (ha_pos j)) (sq_nonneg _)) (Finset.mem_univ i)
    have hsq : (a i * dist o (x i)) ^ 2 ≤ (a_max * Real.sqrt (k : ℝ) * Δ₀) ^ 2 := by
      rw [hsqk]
      have h1 : (a i * dist o (x i)) ^ 2 = a i * (a i * dist o (x i) ^ 2) := by ring
      have h2 : a i * (a i * dist o (x i) ^ 2) ≤ a_max * ((k : ℝ) * a_max * Δ₀ ^ 2) :=
        mul_le_mul (ha i).2 (by linarith) (by have := ha_pos i; positivity) (le_of_lt ha_max_pos)
      linarith
    calc a i * dist o (x i)
        = Real.sqrt ((a i * dist o (x i)) ^ 2) := (Real.sqrt_sq (by have := ha_pos i; positivity)).symm
      _ ≤ Real.sqrt ((a_max * Real.sqrt (k : ℝ) * Δ₀) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = a_max * Real.sqrt (k : ℝ) * Δ₀ := Real.sqrt_sq (by positivity)
  have hship := (max_score_exists hk X x a o z N hN ha_pos).1 e he_ne
  have hu_le : ∀ i : Fin k, normWidth N (e i) ≤ U_bd := by
    intro i
    have hsingle : (1 / (2 * a i)) * (normWidth N (e i) - a i * dist o (x i)) ^ 2 ≤
        (1 / 2) * ∑ j : Fin k, a j * dist o (x j) ^ 2 := by
      have hle_sum := Finset.single_le_sum
        (f := fun j => (1 / (2 * a j)) * (normWidth N (e j) - a j * dist o (x j)) ^ 2)
        (fun j _ => mul_nonneg (by have := ha_pos j; positivity) (sq_nonneg _)) (Finset.mem_univ i)
      dsimp only at hship; linarith
    have hsq : (normWidth N (e i) - a i * dist o (x i)) ^ 2 ≤ (a_max * Real.sqrt (k : ℝ) * Δ₀) ^ 2 := by
      rw [hsqk]
      have h2a : 0 < 2 * a i := by have := ha_pos i; linarith
      have hm := mul_le_mul_of_nonneg_left hsingle (le_of_lt h2a)
      have hcan : 2 * a i * (1 / (2 * a i) * (normWidth N (e i) - a i * dist o (x i)) ^ 2) =
          (normWidth N (e i) - a i * dist o (x i)) ^ 2 := by
        have := ne_of_gt (ha_pos i); field_simp
      have h3 : 2 * a i * ((1 / 2) * ∑ j : Fin k, a j * dist o (x j) ^ 2) ≤
          a_max ^ 2 * (k : ℝ) * Δ₀ ^ 2 := by
        have h4 : 2 * a i * ((1 / 2) * ∑ j : Fin k, a j * dist o (x j) ^ 2) ≤
            2 * a i * ((1 / 2) * (k : ℝ) * a_max * Δ₀ ^ 2) :=
          mul_le_mul_of_nonneg_left hE_le (le_of_lt h2a)
        have h5 : 2 * a i * ((1 / 2) * (k : ℝ) * a_max * Δ₀ ^ 2) =
            a i * ((k : ℝ) * a_max * Δ₀ ^ 2) := by ring
        have h6 : a i * ((k : ℝ) * a_max * Δ₀ ^ 2) ≤ a_max * ((k : ℝ) * a_max * Δ₀ ^ 2) :=
          mul_le_mul_of_nonneg_right (ha i).2 (by positivity)
        linarith
      linarith
    have hdiff : normWidth N (e i) - a i * dist o (x i) ≤ a_max * Real.sqrt (k : ℝ) * Δ₀ := by
      calc normWidth N (e i) - a i * dist o (x i)
          ≤ |normWidth N (e i) - a i * dist o (x i)| := le_abs_self _
        _ = Real.sqrt ((normWidth N (e i) - a i * dist o (x i)) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ ≤ Real.sqrt ((a_max * Real.sqrt (k : ℝ) * Δ₀) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = a_max * Real.sqrt (k : ℝ) * Δ₀ := Real.sqrt_sq (by positivity)
    have har_i := har_le i
    dsimp only [U_bd]; linarith
  have he_le : ∀ i : Fin k, e i ≤ R₀ * N ^ 2 := by
    intro i
    have hw := hu_le i
    unfold normWidth at hw
    rw [div_le_iff₀ hNpos] at hw
    have hsq : Real.sqrt ((e i : ℝ) / 2) ≤ U_bd * (N : ℝ) / lambdaConst := by
      rw [le_div_iff₀ hlam_pos]; linarith
    have hdiv : (e i : ℝ) / 2 ≤ (U_bd * (N : ℝ) / lambdaConst) ^ 2 := by
      calc (e i : ℝ) / 2 = Real.sqrt ((e i : ℝ) / 2) ^ 2 := (Real.sq_sqrt (by positivity)).symm
        _ ≤ (U_bd * (N : ℝ) / lambdaConst) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsq 2
    have hreal : (e i : ℝ) ≤ (R₀ : ℝ) * (N : ℝ) ^ 2 := by
      have hR0 : 2 * (U_bd / lambdaConst) ^ 2 ≤ (R₀ : ℝ) := by
        have := Nat.le_ceil (2 * (U_bd / lambdaConst) ^ 2)
        dsimp only [R₀]; push_cast; linarith
      have hmul := mul_le_mul_of_nonneg_right hR0 (sq_nonneg (N : ℝ))
      have : 2 * (U_bd * (N : ℝ) / lambdaConst) ^ 2 = 2 * (U_bd / lambdaConst) ^ 2 * (N : ℝ) ^ 2 := by ring
      linarith
    exact_mod_cast hreal
  refine ⟨hE_le, fun i => ?_, hu_le, he_le⟩
  have h1 := har_le i
  have h2 : 0 ≤ a_max * Real.sqrt (k : ℝ) * Δ₀ := by positivity
  dsimp only [U_bd]; linarith

/-- Elementary normalized-width difference bound for the fusion cutoff `M`. -/
private lemma QN_M_width_diff_le (N e_i g : ℕ) (hN : 1 ≤ N) (hg_le : g ≤ 2 * N) :
    let M : ℕ := e_i + g + Nat.sqrt (4 * e_i * g) + Nat.sqrt e_i + Nat.sqrt g
    let v : ℝ := lambdaConst / Real.sqrt (N : ℝ)
    normWidth N g ≤ v ∧
    normWidth N M ^ 2 - normWidth N e_i ^ 2 ≤
      2 * normWidth N e_i * v + v ^ 2 +
        (lambdaConst / (N : ℝ)) * (normWidth N e_i + v) := by
  intro M v
  have hlam_pos : 0 < lambdaConst := by unfold lambdaConst; positivity
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hsqN_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
  have hwg_le_v : normWidth N g ≤ v := by
    unfold normWidth; dsimp only [v]
    have hg_r : (g : ℝ) / 2 ≤ (N : ℝ) := by
      have : (g : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hg_le
      linarith
    calc lambdaConst * Real.sqrt ((g : ℝ) / 2) / (N : ℝ)
        ≤ lambdaConst * Real.sqrt (N : ℝ) / (N : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hg_r)
            (le_of_lt hlam_pos)) (le_of_lt hNpos)
      _ = lambdaConst / Real.sqrt (N : ℝ) := by
          have hsq : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) :=
            Real.mul_self_sqrt (le_of_lt hNpos)
          field_simp [ne_of_gt hsqN_pos, ne_of_gt hNpos]; linarith
  refine ⟨hwg_le_v, ?_⟩
  have hwsq : ∀ m : ℕ, normWidth N m ^ 2 = (lambdaConst ^ 2 / (2 * (N : ℝ) ^ 2)) * (m : ℝ) := fun m => by
    unfold normWidth; rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
  have hM_real : (M : ℝ) ≤ (e_i : ℝ) + (g : ℝ) + 2 * Real.sqrt (e_i : ℝ) * Real.sqrt (g : ℝ) +
      Real.sqrt (e_i : ℝ) + Real.sqrt (g : ℝ) := by
    have h1 : (Nat.sqrt (4 * e_i * g) : ℝ) ≤ 2 * Real.sqrt (e_i : ℝ) * Real.sqrt (g : ℝ) := by
      calc (Nat.sqrt (4 * e_i * g) : ℝ) ≤ Real.sqrt ((4 * e_i * g : ℕ) : ℝ) :=
            Real.le_sqrt_of_sq_le (by rw [sq]; exact_mod_cast Nat.sqrt_le _)
        _ = Real.sqrt (4 * ((e_i : ℝ) * (g : ℝ))) := by push_cast; ring_nf
        _ = 2 * Real.sqrt (e_i : ℝ) * Real.sqrt (g : ℝ) := by
            rw [Real.sqrt_mul (by norm_num), Real.sqrt_mul (Nat.cast_nonneg _)]
            have h4 : Real.sqrt 4 = 2 := by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
            rw [h4, mul_assoc]
    have h2 : (Nat.sqrt e_i : ℝ) ≤ Real.sqrt (e_i : ℝ) :=
      Real.le_sqrt_of_sq_le (by rw [sq]; exact_mod_cast Nat.sqrt_le _)
    have h3 : (Nat.sqrt g : ℝ) ≤ Real.sqrt (g : ℝ) :=
      Real.le_sqrt_of_sq_le (by rw [sq]; exact_mod_cast Nat.sqrt_le _)
    dsimp only [M]; push_cast; linarith
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq2_pow : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq2_ge1 : (1 : ℝ) ≤ Real.sqrt 2 := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt 2 := Real.sqrt_le_sqrt (by norm_num)
  have hprod_id : (lambdaConst ^ 2 / (2 * (N : ℝ) ^ 2)) * (2 * Real.sqrt (e_i : ℝ) * Real.sqrt (g : ℝ)) =
      2 * normWidth N e_i * normWidth N g := by
    unfold normWidth
    rw [Real.sqrt_div (Nat.cast_nonneg _), Real.sqrt_div (Nat.cast_nonneg _)]
    field_simp [ne_of_gt hNpos, ne_of_gt hsq2_pos]; rw [hsq2_pow]; ring
  have hsq_lin : ∀ m : ℕ, (lambdaConst ^ 2 / (2 * (N : ℝ) ^ 2)) * Real.sqrt (m : ℝ) ≤
      (lambdaConst / (N : ℝ)) * normWidth N m := fun m => by
    unfold normWidth; rw [Real.sqrt_div (Nat.cast_nonneg _)]
    have h1 : (lambdaConst ^ 2 / (2 * (N : ℝ) ^ 2)) * Real.sqrt (m : ℝ) =
        (lambdaConst / (N : ℝ)) * (lambdaConst * (Real.sqrt (m : ℝ) / Real.sqrt 2) / (N : ℝ)) * (1 / Real.sqrt 2) := by
      field_simp [ne_of_gt hNpos, ne_of_gt hsq2_pos]; rw [hsq2_pow]; ring
    rw [h1]
    have hinv : 1 / Real.sqrt 2 ≤ 1 := (div_le_one hsq2_pos).mpr hsq2_ge1
    have hfac : 0 ≤ (lambdaConst / (N : ℝ)) * (lambdaConst * (Real.sqrt (m : ℝ) / Real.sqrt 2) / (N : ℝ)) := by positivity
    nlinarith
  have hmul := mul_le_mul_of_nonneg_left hM_real (by positivity : 0 ≤ lambdaConst ^ 2 / (2 * (N : ℝ) ^ 2))
  rw [← hwsq M] at hmul
  have hwg_nn : 0 ≤ normWidth N g := by unfold normWidth; positivity
  have hwe_nn : 0 ≤ normWidth N e_i := by unfold normWidth; positivity
  have hwg_sq : normWidth N g ^ 2 ≤ v ^ 2 := pow_le_pow_left₀ hwg_nn hwg_le_v 2
  have hprod_le : 2 * normWidth N e_i * normWidth N g ≤ 2 * normWidth N e_i * v := by nlinarith
  have hlin_g : (lambdaConst / (N : ℝ)) * normWidth N g ≤ (lambdaConst / (N : ℝ)) * v :=
    mul_le_mul_of_nonneg_left hwg_le_v (by positivity)
  have hbase_e := hwsq e_i
  have hbase_g := hwsq g
  have hse := hsq_lin e_i
  have hsg := hsq_lin g
  linarith

/-- Pure real-arithmetic error budget dividing the `dist_ext_upper_bound` inequality by
`(lambdaConst - δ_c') * √N` to conclude `d_ext ≤ 2 * lam_i * u_i + δ₁`. -/
private lemma QN_dist_budget_le
    (k N R_N D_max M R_coef : ℕ) (hN1 : 1 ≤ N) (hk : 1 < k)
    (d_ext u_i w_g w_M_diff lam_i μ_max U_bd δ₁ δ_c' S_max K_log δ_log C_alg H_scale : ℝ)
    (_hd_nn : 0 ≤ d_ext) (hu_nn : 0 ≤ u_i) (hu_le : u_i ≤ U_bd) (hU_ge1 : 1 ≤ U_bd)
    (hlam_pos_i : 0 < lam_i) (hlam_le : lam_i ≤ μ_max) (hμ_pos : 0 < μ_max)
    (hδ₁_pos : 0 < δ₁) (hδc_pos : 0 < δ_c') (hδc_half : δ_c' ≤ lambdaConst / 2)
    (hδc_bd : δ_c' ≤ lambdaConst * δ₁ / (12 * μ_max * U_bd))
    (hH_pos : 0 < H_scale) (hH_le : H_scale ≤ S_max) (hS_pos : 0 < S_max)
    (hδlog_eq : δ_log = (lambdaConst / 2) * (δ₁ / 3) / (3 * S_max))
    (hK_def : ((k + 1) * (k + 1) + 1 : ℝ) * ((k + 1 : ℝ) * (R_coef : ℝ)) +
      3 * (k : ℝ) * (2 * (R_coef : ℝ) + 1) + 1 ≤ K_log)
    (hRN_eq : R_N = R_coef * N ^ 2) (hD_eq : D_max = ((k + 1) * (k + 1) + 1) * ((k + 1) * R_N))
    (hM_le : M ≤ R_N)
    (hlog_N : Real.log (K_log * (N : ℝ) ^ 2) / Real.sqrt (N : ℝ) ≤ δ_log)
    (hCalg_eq : C_alg = 2 * (2 * μ_max * lambdaConst + μ_max * (U_bd + lambdaConst)))
    (hsqN_ge : 3 * C_alg / δ₁ ≤ Real.sqrt (N : ℝ))
    (hwg_nn : 0 ≤ w_g) (hwg_le : w_g ≤ lambdaConst / Real.sqrt (N : ℝ))
    (hwM : w_M_diff ≤ 2 * u_i * (lambdaConst / Real.sqrt (N : ℝ)) +
      (lambdaConst / Real.sqrt (N : ℝ)) ^ 2 +
      (lambdaConst / (N : ℝ)) * (u_i + lambdaConst / Real.sqrt (N : ℝ)))
    (hmain : d_ext * ((lambdaConst - δ_c') * Real.sqrt (N : ℝ)) ≤
      (N : ℝ) * (lam_i * w_M_diff + μ_max * w_g ^ 2) +
        H_scale * (Real.log (3 * (k : ℝ) * (2 * (R_N : ℝ) + 1)) +
          Real.log ((D_max + 1 : ℕ) : ℝ) + Real.log ((M + 1 : ℕ) : ℝ))) :
    d_ext ≤ 2 * lam_i * u_i + δ₁ := by
  have hlam_pos : 0 < lambdaConst := by unfold lambdaConst; positivity
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hsqN_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
  have hdenom_ge : lambdaConst / 2 ≤ lambdaConst - δ_c' := by linarith
  have hlc_pos : 0 < lambdaConst - δ_c' := by linarith
  have hdenom_pos : 0 < (lambdaConst - δ_c') * Real.sqrt (N : ℝ) := mul_pos hlc_pos hsqN_pos
  have hU_pos : 0 < U_bd := lt_of_lt_of_le zero_lt_one hU_ge1
  let v : ℝ := lambdaConst / Real.sqrt (N : ℝ)
  have hNv : (N : ℝ) * v = lambdaConst * Real.sqrt (N : ℝ) := by
    dsimp only [v]
    have hsq : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) := Real.mul_self_sqrt (le_of_lt hNpos)
    field_simp [ne_of_gt hsqN_pos]; linarith
  have hNsq_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
    nlinarith
  have hRN_r : (R_N : ℝ) = (R_coef : ℝ) * (N : ℝ) ^ 2 := by rw [hRN_eq]; push_cast; rfl
  have hl1 : Real.log (3 * (k : ℝ) * (2 * (R_N : ℝ) + 1)) ≤ Real.log (K_log * (N : ℝ) ^ 2) :=
    Real.log_le_log (by positivity) (by
      rw [hRN_r]
      have h1 : 3 * (k : ℝ) * (2 * ((R_coef : ℝ) * (N : ℝ) ^ 2) + 1) ≤
          (3 * (k : ℝ) * (2 * (R_coef : ℝ) + 1)) * (N : ℝ) ^ 2 := by
        have h3k : (0 : ℝ) ≤ 3 * (k : ℝ) := by positivity
        have := mul_le_mul_of_nonneg_left hNsq_ge1 h3k
        linarith
      have h2 : 3 * (k : ℝ) * (2 * (R_coef : ℝ) + 1) ≤ K_log := by
        have : (0 : ℝ) ≤ ((k + 1) * (k + 1) + 1 : ℝ) * ((k + 1 : ℝ) * (R_coef : ℝ)) + 1 := by positivity
        linarith
      exact le_trans h1 (mul_le_mul_of_nonneg_right h2 (sq_nonneg (N : ℝ))))
  have hl2 : Real.log ((D_max + 1 : ℕ) : ℝ) ≤ Real.log (K_log * (N : ℝ) ^ 2) :=
    Real.log_le_log (by positivity) (by
      have hD_r : ((D_max + 1 : ℕ) : ℝ) =
          ((k + 1) * (k + 1) + 1 : ℝ) * ((k + 1 : ℝ) * (R_coef : ℝ)) * (N : ℝ) ^ 2 + 1 := by
        rw [hD_eq, hRN_eq]; push_cast; ring
      rw [hD_r]
      have h1 : ((k + 1) * (k + 1) + 1 : ℝ) * ((k + 1 : ℝ) * (R_coef : ℝ)) * (N : ℝ) ^ 2 + 1 ≤
          (((k + 1) * (k + 1) + 1 : ℝ) * ((k + 1 : ℝ) * (R_coef : ℝ)) + 1) * (N : ℝ) ^ 2 := by
        linarith
      have h2 : ((k + 1) * (k + 1) + 1 : ℝ) * ((k + 1 : ℝ) * (R_coef : ℝ)) + 1 ≤ K_log := by
        have : (0 : ℝ) ≤ 3 * (k : ℝ) * (2 * (R_coef : ℝ) + 1) := by positivity
        linarith
      exact le_trans h1 (mul_le_mul_of_nonneg_right h2 (sq_nonneg (N : ℝ))))
  have hl3 : Real.log ((M + 1 : ℕ) : ℝ) ≤ Real.log (K_log * (N : ℝ) ^ 2) :=
    Real.log_le_log (by positivity) (by
      have h1 : ((M + 1 : ℕ) : ℝ) ≤ (R_coef : ℝ) * (N : ℝ) ^ 2 + 1 := by
        have : ((M + 1 : ℕ) : ℝ) ≤ (R_N : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hM_le 1
        linarith [hRN_r]
      have h2 : (R_coef : ℝ) + 1 ≤ K_log := by
        have h3k : (R_coef : ℝ) ≤ 3 * (k : ℝ) * (2 * (R_coef : ℝ) + 1) := by
          have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
          have hRc : (0 : ℝ) ≤ (R_coef : ℝ) := Nat.cast_nonneg _
          have : (1 : ℝ) * (2 * (R_coef : ℝ) + 1) ≤ 3 * (k : ℝ) * (2 * (R_coef : ℝ) + 1) :=
            mul_le_mul_of_nonneg_right (by linarith) (by linarith)
          linarith
        have hpos : (0 : ℝ) ≤ ((k + 1) * (k + 1) + 1 : ℝ) * ((k + 1 : ℝ) * (R_coef : ℝ)) := by positivity
        linarith
      have h3 : (R_coef : ℝ) * (N : ℝ) ^ 2 + 1 ≤ ((R_coef : ℝ) + 1) * (N : ℝ) ^ 2 := by linarith
      exact le_trans (le_trans h1 h3) (mul_le_mul_of_nonneg_right h2 (sq_nonneg (N : ℝ))))
  have hlog_term : H_scale * (Real.log (3 * (k : ℝ) * (2 * (R_N : ℝ) + 1)) +
      Real.log ((D_max + 1 : ℕ) : ℝ) + Real.log ((M + 1 : ℕ) : ℝ)) /
      ((lambdaConst - δ_c') * Real.sqrt (N : ℝ)) ≤ δ₁ / 3 := by
    rw [div_le_iff₀ hdenom_pos]
    have h3log : Real.log (K_log * (N : ℝ) ^ 2) ≤ δ_log * Real.sqrt (N : ℝ) :=
      (div_le_iff₀ hsqN_pos).mp hlog_N
    have hsum3 : Real.log (3 * (k : ℝ) * (2 * (R_N : ℝ) + 1)) +
        Real.log ((D_max + 1 : ℕ) : ℝ) + Real.log ((M + 1 : ℕ) : ℝ) ≤
        3 * (δ_log * Real.sqrt (N : ℝ)) := by linarith
    have hδlog_nn : 0 ≤ δ_log := by rw [hδlog_eq]; positivity
    have hstep1 : H_scale * (Real.log (3 * (k : ℝ) * (2 * (R_N : ℝ) + 1)) +
        Real.log ((D_max + 1 : ℕ) : ℝ) + Real.log ((M + 1 : ℕ) : ℝ)) ≤
        S_max * (3 * (δ_log * Real.sqrt (N : ℝ))) :=
      le_trans (mul_le_mul_of_nonneg_left hsum3 (le_of_lt hH_pos))
        (mul_le_mul_of_nonneg_right hH_le (by positivity))
    have hsimp : S_max * (3 * (δ_log * Real.sqrt (N : ℝ))) =
        (lambdaConst / 2) * Real.sqrt (N : ℝ) * (δ₁ / 3) := by
      rw [hδlog_eq]; field_simp [ne_of_gt hS_pos]
    have hstep2 : (lambdaConst / 2) * Real.sqrt (N : ℝ) * (δ₁ / 3) ≤
        δ₁ / 3 * ((lambdaConst - δ_c') * Real.sqrt (N : ℝ)) := by
      calc (lambdaConst / 2) * Real.sqrt (N : ℝ) * (δ₁ / 3)
          = (δ₁ / 3) * ((lambdaConst / 2) * Real.sqrt (N : ℝ)) := by ring
        _ ≤ (δ₁ / 3) * ((lambdaConst - δ_c') * Real.sqrt (N : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hdenom_ge (le_of_lt hsqN_pos)) (by positivity)
    linarith
  have halg_term : (N : ℝ) * (lam_i * (v ^ 2 + (lambdaConst / (N : ℝ)) * (u_i + v)) +
      μ_max * w_g ^ 2) / ((lambdaConst - δ_c') * Real.sqrt (N : ℝ)) ≤ δ₁ / 3 := by
    have hv_le_c : v ≤ lambdaConst := by
      dsimp only [v]
      have h1 : 1 ≤ Real.sqrt (N : ℝ) := by
        calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
          _ ≤ Real.sqrt (N : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hN1)
      exact (div_le_iff₀ hsqN_pos).mpr (by simpa using mul_le_mul_of_nonneg_left h1 (le_of_lt hlam_pos))
    have h1 : (N : ℝ) * v ^ 2 = lambdaConst ^ 2 := by
      dsimp only [v]; rw [div_pow, Real.sq_sqrt (le_of_lt hNpos)]; field_simp [ne_of_gt hNpos]
    have h2 : (N : ℝ) * (lambdaConst / (N : ℝ)) = lambdaConst := mul_div_cancel₀ _ (ne_of_gt hNpos)
    have hwg_sq : w_g ^ 2 ≤ v ^ 2 := pow_le_pow_left₀ hwg_nn hwg_le 2
    have hnum_le : (N : ℝ) * (lam_i * (v ^ 2 + (lambdaConst / (N : ℝ)) * (u_i + v)) + μ_max * w_g ^ 2) ≤
        lambdaConst * (2 * μ_max * lambdaConst + μ_max * (U_bd + lambdaConst)) := by
      have ha1 : lam_i * v ^ 2 ≤ μ_max * v ^ 2 := mul_le_mul_of_nonneg_right hlam_le (sq_nonneg v)
      have ha2 : lam_i * ((lambdaConst / (N : ℝ)) * (u_i + v)) ≤
          μ_max * ((lambdaConst / (N : ℝ)) * (U_bd + lambdaConst)) :=
        mul_le_mul hlam_le (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
          (by positivity) (le_of_lt hμ_pos)
      have ha3 : μ_max * w_g ^ 2 ≤ μ_max * v ^ 2 := mul_le_mul_of_nonneg_left hwg_sq (le_of_lt hμ_pos)
      have h3 : (N : ℝ) * (lam_i * (v ^ 2 + (lambdaConst / (N : ℝ)) * (u_i + v)) + μ_max * w_g ^ 2) ≤
          (N : ℝ) * (2 * μ_max * v ^ 2 + μ_max * ((lambdaConst / (N : ℝ)) * (U_bd + lambdaConst))) :=
        mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hNpos)
      have h4 : (N : ℝ) * (2 * μ_max * v ^ 2 + μ_max * ((lambdaConst / (N : ℝ)) * (U_bd + lambdaConst))) =
          lambdaConst * (2 * μ_max * lambdaConst + μ_max * (U_bd + lambdaConst)) := by
        calc _ = 2 * μ_max * ((N : ℝ) * v ^ 2) + μ_max * ((N : ℝ) * (lambdaConst / (N : ℝ))) * (U_bd + lambdaConst) := by ring
          _ = 2 * μ_max * lambdaConst ^ 2 + μ_max * lambdaConst * (U_bd + lambdaConst) := by rw [h1, h2]
          _ = _ := by ring
      linarith
    rw [div_le_iff₀ hdenom_pos]
    have hmul := mul_le_mul_of_nonneg_left hsqN_ge (by positivity : 0 ≤ (lambdaConst / 2) * (δ₁ / 3))
    have hsimp : (lambdaConst / 2) * (δ₁ / 3) * (3 * C_alg / δ₁) =
        lambdaConst * (2 * μ_max * lambdaConst + μ_max * (U_bd + lambdaConst)) := by
      rw [hCalg_eq]; field_simp [ne_of_gt hδ₁_pos]
    have hstep : (lambdaConst / 2) * (δ₁ / 3) * Real.sqrt (N : ℝ) ≤
        δ₁ / 3 * ((lambdaConst - δ_c') * Real.sqrt (N : ℝ)) := by
      calc (lambdaConst / 2) * (δ₁ / 3) * Real.sqrt (N : ℝ)
          = (δ₁ / 3) * ((lambdaConst / 2) * Real.sqrt (N : ℝ)) := by ring
        _ ≤ (δ₁ / 3) * ((lambdaConst - δ_c') * Real.sqrt (N : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hdenom_ge (le_of_lt hsqN_pos)) (by positivity)
    linarith
  have hmain_term : (N : ℝ) * (lam_i * (2 * u_i * v)) /
      ((lambdaConst - δ_c') * Real.sqrt (N : ℝ)) ≤ 2 * lam_i * u_i + δ₁ / 3 := by
    have hnum : (N : ℝ) * (lam_i * (2 * u_i * v)) = (2 * lam_i * u_i) * (lambdaConst * Real.sqrt (N : ℝ)) := by
      calc _ = (2 * lam_i * u_i) * ((N : ℝ) * v) := by ring
        _ = _ := by rw [hNv]
    rw [hnum]
    have hdiv_eq : (2 * lam_i * u_i) * (lambdaConst * Real.sqrt (N : ℝ)) /
        ((lambdaConst - δ_c') * Real.sqrt (N : ℝ)) =
        (2 * lam_i * u_i) * (1 + δ_c' / (lambdaConst - δ_c')) := by
      field_simp [ne_of_gt hsqN_pos, ne_of_gt hlc_pos]; ring
    rw [hdiv_eq]
    have hfrac : δ_c' / (lambdaConst - δ_c') ≤ δ₁ / (6 * μ_max * U_bd) := by
      rw [div_le_iff₀ hlc_pos]
      have h1 : δ_c' ≤ (δ₁ / (6 * μ_max * U_bd)) * (lambdaConst / 2) := by
        have : (δ₁ / (6 * μ_max * U_bd)) * (lambdaConst / 2) = lambdaConst * δ₁ / (12 * μ_max * U_bd) := by ring
        linarith
      have h2 := mul_le_mul_of_nonneg_left hdenom_ge (by positivity : 0 ≤ δ₁ / (6 * μ_max * U_bd))
      linarith
    have h1 : 2 * lam_i * u_i ≤ 2 * μ_max * U_bd :=
      mul_le_mul (by linarith) hu_le hu_nn (by positivity)
    have h2 := mul_le_mul h1 hfrac (by positivity) (by positivity)
    have h3 : 2 * μ_max * U_bd * (δ₁ / (6 * μ_max * U_bd)) = δ₁ / 3 := by
      field_simp [ne_of_gt hμ_pos, ne_of_gt hU_pos]; ring
    linarith
  have hstep_div : d_ext * ((lambdaConst - δ_c') * Real.sqrt (N : ℝ)) ≤
      (N : ℝ) * (lam_i * (2 * u_i * v)) +
      (N : ℝ) * (lam_i * (v ^ 2 + (lambdaConst / (N : ℝ)) * (u_i + v)) + μ_max * w_g ^ 2) +
      H_scale * (Real.log (3 * (k : ℝ) * (2 * (R_N : ℝ) + 1)) +
        Real.log ((D_max + 1 : ℕ) : ℝ) + Real.log ((M + 1 : ℕ) : ℝ)) := by
    have h2 := mul_le_mul_of_nonneg_left hwM (le_of_lt hlam_pos_i)
    have h3 := mul_le_mul_of_nonneg_left h2 (le_of_lt hNpos)
    linarith
  have hdiv := (le_div_iff₀ hdenom_pos).mpr hstep_div
  rw [add_div, add_div] at hdiv
  linarith

/-- Core lower bound `Q_N ≥ E - η` for positive-scale configurations (`X.price hk x = some H`),
uniform over `X, x, a, o, z` with bounded diameter and weights. -/
private lemma QN_ge_E_sub_eta {F : Type} [Field F] [IsAlgClosed F]
    (hSync : ∀ {k : ℕ} (hk : 1 < k) (H : ScalePrice F k hk)
      {ι : Type} [Fintype ι] (n : ι → Fin (k + 1) → ℕ)
      (U : ∀ i : ι, (∀ s : Fin (k + 1), Fin (n i s)) → Polynomial F)
      (Ω : Set F), Ωᶜ.Finite → ∀ (h_bd : ι → ℝ),
      let T : ι → F → MME.TensorObj F (k + 1) :=
        fun i s => coordTensor F (n i) (fun idx => (U i idx).eval s)
      (∀ (l : List ι) (s : F), l ≠ [] → s ∈ Ω → (∀ i ∈ l, (T i s).t ≠ 0) →
        Price.betaLower (some H)
          (l.foldr (fun i acc => MME.TensorObj.kron (T i s) acc) MME.TensorObj.oneObj) ≤
          (l.map h_bd).sum) →
      ∃ P_ext : Price F (k + 1) (by omega),
        P_ext.scale = H.scale ∧
        Price.Extends (some H) P_ext ∧
        ∀ (i : ι) (s : F), s ∈ Ω → (T i s).t ≠ 0 → P_ext.eval (T i s) ≤ h_bd i)
    (hBaryMin : ∀ (X : SpectralSpace F) [SquaredMidpointSpace X.carrier],
      SquaredMidpointSpace.seg = X.seg →
      ∀ {k : ℕ} (hk : 1 < k) (x : Fin k → X.carrier) (a : Fin k → ℝ) (o : X.carrier),
        (∀ i : Fin k, 0 < a i) →
        (∀ z : X.carrier, ∑ i : Fin k, a i * dist o (x i) ^ 2 ≤
          ∑ i : Fin k, a i * dist z (x i) ^ 2) →
        ∀ (P_ext : Price F (k + 1) (by omega)),
          (X.price hk x).Extends P_ext →
          ∑ i : Fin k, a i * dist o (x i) ^ 2 ≤
            ∑ i : Fin k, a i * P_ext.dist (Fin.castSucc i) (Fin.last k) ^ 2)
    (k : ℕ) (hk : 1 < k) (Δ₀ a_min a_max η : ℝ)
    (hΔ : 0 ≤ Δ₀) (ha_min : 0 < a_min) (ha_le : a_min ≤ a_max) (hη : 0 < η) :
    ∃ N₁ : ℕ, 1 ≤ N₁ ∧
      ∀ (X : SpectralSpace F) [SquaredMidpointSpace X.carrier],
        SquaredMidpointSpace.seg = X.seg →
        ∀ (x : Fin k → X.carrier), (∀ i j : Fin k, dist (x i) (x j) ≤ Δ₀) →
        ∀ (a : Fin k → ℝ), (∀ i : Fin k, a_min ≤ a i ∧ a i ≤ a_max) →
        ∀ (o : X.carrier),
          (∀ z : X.carrier, ∑ i : Fin k, a i * dist o (x i) ^ 2 ≤
            ∑ i : Fin k, a i * dist z (x i) ^ 2) →
        ∀ (z : Fin k → F), Function.Injective z →
        ∀ (H : ScalePrice F k hk), X.price hk x = some H →
        ∀ (N : ℕ), N₁ ≤ N →
        ∀ (e : Fin k → ℕ),
          let lam (i : Fin k) : ℝ := 1 / (2 * a i)
          let score (h : Fin k → ℕ) : ℝ :=
            (X.price hk x).eval (cauchyTensorObj F z h) / (N : ℝ) -
              ∑ i : Fin k, lam i * normWidth N (h i) ^ 2
          (cauchyTensorObj F z e).t ≠ 0 →
          0 ≤ score e →
          (∀ h : Fin k → ℕ, (cauchyTensorObj F z h).t ≠ 0 → score h ≤ score e) →
          (1 / 2) * ∑ i : Fin k, a i * dist o (x i) ^ 2 - η ≤
            ∑ i : Fin k, lam i * normWidth N (e i) ^ 2 := by
  have hlam_pos : 0 < lambdaConst := by unfold lambdaConst; positivity
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have ha_max_pos : 0 < a_max := lt_of_lt_of_le ha_min ha_le
  let U_bd : ℝ := 2 * a_max * Real.sqrt (k : ℝ) * Δ₀ + 1
  have hU_ge1 : 1 ≤ U_bd := by
    dsimp only [U_bd]
    have : 0 ≤ 2 * a_max * Real.sqrt (k : ℝ) * Δ₀ := by positivity
    linarith
  have hU_pos : 0 < U_bd := lt_of_lt_of_le zero_lt_one hU_ge1
  let R₀ : ℕ := Nat.ceil (2 * (U_bd / lambdaConst) ^ 2) + 1
  let μ_max : ℝ := 1 / (2 * a_min)
  have hμ_pos : 0 < μ_max := by positivity
  let δ₁ : ℝ := min 1 (η / ((k : ℝ) * (U_bd + a_max)))
  have hδ₁_pos : 0 < δ₁ := lt_min zero_lt_one (div_pos hη (by positivity))
  have hδ₁_err : (k : ℝ) * (δ₁ * U_bd + δ₁ ^ 2 * a_max / 2) ≤ η := by
    have h1 : δ₁ ^ 2 ≤ δ₁ := by nlinarith [min_le_left (1 : ℝ) (η / ((k : ℝ) * (U_bd + a_max)))]
    have h2 : δ₁ * U_bd + δ₁ ^ 2 * a_max / 2 ≤ δ₁ * (U_bd + a_max) := by nlinarith
    have h3 : δ₁ ≤ η / ((k : ℝ) * (U_bd + a_max)) := min_le_right _ _
    have h4 : (k : ℝ) * (δ₁ * (U_bd + a_max)) ≤ η := by
      rw [le_div_iff₀ (by positivity)] at h3; linarith
    have := mul_le_mul_of_nonneg_left h2 (le_of_lt hk_pos); linarith
  let δ_c' : ℝ := min (lambdaConst / 2) (lambdaConst * δ₁ / (12 * μ_max * U_bd))
  have hδc_pos : 0 < δ_c' := lt_min (by positivity) (by positivity)
  have hδc_half : δ_c' ≤ lambdaConst / 2 := min_le_left _ _
  obtain ⟨M₀_dim, hM₀_dim⟩ := lambda_dim_growth.2.2 δ_c' hδc_pos
  let R_coef : ℕ := 4 * R₀ + 6
  let K_log : ℝ := max 1 (((k + 1) * (k + 1) + 1 : ℝ) * ((k + 1 : ℝ) * (R_coef : ℝ)) +
    3 * (k : ℝ) * (2 * (R_coef : ℝ) + 1) + 1)
  have hK_ge1 : 1 ≤ K_log := le_max_left _ _
  let S_max : ℝ := (k : ℝ) * Δ₀ + 1
  have hS_pos : 0 < S_max := by dsimp only [S_max]; positivity
  let δ_log : ℝ := (lambdaConst / 2) * (δ₁ / 3) / (3 * S_max)
  have hδlog_pos : 0 < δ_log := by positivity
  obtain ⟨N_log, _, hN_log⟩ := log_div_sqrt_le K_log δ_log hK_ge1 hδlog_pos
  let C_alg : ℝ := 2 * (2 * μ_max * lambdaConst + μ_max * (U_bd + lambdaConst))
  let N_alg : ℕ := Nat.ceil ((3 * C_alg / δ₁) ^ 2) + 1
  let N₁ : ℕ := max 1 (max M₀_dim (max N_log N_alg))
  refine ⟨N₁, le_max_left _ _, ?_⟩
  intro X instSMS hseg x hx a ha o ho z hz H hprice N hN e lam score he_ne hsc_nn hsc_max
  have hN1 : 1 ≤ N := le_trans (le_max_left _ _) hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have ha_pos : ∀ i : Fin k, 0 < a i := fun i => lt_of_lt_of_le ha_min (ha i).1
  have hlam_bd : ∀ i : Fin k, 0 < lam i ∧ lam i ≤ μ_max := fun i =>
    ⟨by dsimp only [lam]; have := ha_pos i; positivity,
      one_div_le_one_div_of_le (by linarith) (by have := (ha i).1; linarith)⟩
  have ⟨_, _, hu_le, he_le⟩ :=
    QN_width_and_e_bound hk X x Δ₀ a_min a_max hΔ ha_min ha_le hx a ha o ho z N hN1 e he_ne hsc_nn
  let R_N : ℕ := R_coef * N ^ 2
  have hRN_pos : 1 ≤ R_N := Nat.mul_pos (by dsimp only [R_coef]; omega) (pow_pos hN1 2)
  let B_N : ℝ := score e
  have hB_some : ∀ h : Fin k → ℕ, (cauchyTensorObj F z h).t ≠ 0 →
      Price.eval (some H) (cauchyTensorObj F z h) / (N : ℝ) -
        ∑ j : Fin k, lam j * normWidth N (h j) ^ 2 ≤ B_N := fun h hh => by
    rw [← hprice]; exact hsc_max h hh
  obtain ⟨U_pol, hU_iso, hU_beta⟩ :=
    betaLower_cauchy_prod_le hk H z hz N R_N hN1 hRN_pos B_N hsc_nn lam μ_max hlam_bd hB_some
  let ι := (Fin k → Fin (R_N + 1)) × Fin (R_N + 1)
  let dims (p : ι) (s : Fin (k + 1)) : ℕ :=
    strictPartDim ((Fin.snoc (fun j => (p.1 j).1) p.2.1 : Fin (k + 1) → ℕ) s)
  let Ω : Set F := { s : F | ∀ j : Fin k, s ≠ z j }
  have hΩ_fin : Ωᶜ.Finite := by
    have hEq : Ωᶜ = Set.range z := by
      ext s; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Ω, Set.mem_range]; push Not
      exact ⟨fun ⟨j, hj⟩ => ⟨j, hj.symm⟩, fun ⟨j, hj⟩ => ⟨j, hj.symm⟩⟩
    rw [hEq]; exact Set.finite_range z
  let h_bd : ι → ℝ := fun p =>
    (N : ℝ) * (B_N + (∑ j : Fin k, lam j * normWidth N (p.1 j).1 ^ 2) +
      μ_max * normWidth N p.2.1 ^ 2) +
    H.scale * Real.log (3 * (k : ℝ) * (2 * (R_N : ℝ) + 1))
  obtain ⟨P_ext, hPext_scale, hPext_ext, hPext_bd⟩ :=
    hSync hk H dims U_pol Ω hΩ_fin h_bd hU_beta
  have hHscale_le : H.scale ≤ S_max := by
    have hsc := price_scale_le_sum_dist (X.price hk x)
    rw [hprice] at hsc
    have hsum_le : ∑ j ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin k),
        Price.dist (some H) ⟨0, by omega⟩ j ≤ (k : ℝ) * Δ₀ := by
      calc _ ≤ ∑ j ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin k), Δ₀ :=
            Finset.sum_le_sum fun j _ => by rw [← hprice, X.price_edge hk x]; exact hx _ j
        _ ≤ ∑ _j : Fin k, Δ₀ :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun _ _ _ => hΔ)
        _ = (k : ℝ) * Δ₀ := by simp
    change H.scale ≤ _ at hsc; dsimp only [S_max]; linarith
  have h2N_ge : M₀_dim ≤ 2 * N := by
    have : M₀_dim ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN; omega
  obtain ⟨g, hg_le, hg_log⟩ := hM₀_dim (2 * N) h2N_ge
  have hg_log' : (lambdaConst - δ_c') * Real.sqrt (N : ℝ) ≤ Real.log (strictPartDim g : ℝ) := by
    have hsq : Real.sqrt (((2 * N : ℕ) : ℝ) / 2) = Real.sqrt (N : ℝ) := by congr 1; push_cast; ring
    rwa [hsq] at hg_log
  have hg_dim_pos : 0 < strictPartDim g := by
    by_contra h0
    have hdim0 : strictPartDim g = 0 := by omega
    rw [hdim0, Nat.cast_zero, Real.log_zero] at hg_log'
    have hlc : 0 < lambdaConst - δ_c' := by linarith
    have : 0 < (lambdaConst - δ_c') * Real.sqrt (N : ℝ) := mul_pos hlc (Real.sqrt_pos.mpr hNpos)
    linarith
  have hg_le_RN : g ≤ R_N := by
    have hNle : N ≤ N ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right N hN1
    calc g ≤ 2 * N := hg_le
      _ ≤ 2 * N ^ 2 := Nat.mul_le_mul_left 2 hNle
      _ ≤ R_coef * N ^ 2 := Nat.mul_le_mul_right _ (by dsimp only [R_coef]; omega)
  have he_even : (∑ j : Fin k, e j) % 2 = 0 := by
    by_contra hnot; exact he_ne (cauchy_zero_of_odd_sum z e (by omega))
  have hdist_le : ∀ i : Fin k,
      P_ext.dist (Fin.castSucc i) (Fin.last k) ≤ 2 * lam i * normWidth N (e i) + δ₁ := by
    intro i
    let M : ℕ := e i + g + Nat.sqrt (4 * e i * g) + Nat.sqrt (e i) + Nat.sqrt g
    have hM_le_RN : M ≤ R_N := by
      have h1 : Nat.sqrt (4 * e i * g) ≤ 2 * e i + g := by
        by_contra hlt; push Not at hlt; have := Nat.sqrt_le (4 * e i * g); nlinarith
      have h2 : Nat.sqrt (e i) ≤ e i := Nat.sqrt_le_self _
      have h3 : Nat.sqrt g ≤ g := Nat.sqrt_le_self _
      have h4 := he_le i
      have hNle : N ≤ N ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right N hN1
      calc M ≤ 4 * e i + 3 * g := by dsimp only [M]; omega
        _ ≤ 4 * (R₀ * N ^ 2) + 3 * (2 * N ^ 2) :=
          Nat.add_le_add (Nat.mul_le_mul_left 4 h4)
            (Nat.mul_le_mul_left 3 (le_trans hg_le (Nat.mul_le_mul_left 2 hNle)))
        _ = R_N := by dsimp only [R_N, R_coef]; ring
    let D_max : ℕ := ((k + 1) * (k + 1) + 1) * ((k + 1) * R_N)
    let B_uni : ℝ :=
      (N : ℝ) * (B_N + (∑ j ∈ Finset.univ.erase i, lam j * normWidth N (e j) ^ 2) +
        lam i * normWidth N M ^ 2 + μ_max * normWidth N g ^ 2) +
      H.scale * Real.log (3 * (k : ℝ) * (2 * (R_N : ℝ) + 1))
    let B_max : ℝ := B_uni + H.scale * Real.log ((D_max + 1 : ℕ) : ℝ)
    have hTheta_bd : ∀ h_val : Fin (M + 1),
        let h_vec := Function.update e i h_val.1
        let m_vec : Fin (k + 1) → ℕ := Fin.snoc h_vec g
        let twoPt := Classical.choose cauchy_cluster_fusion
        let c_theta (IJ : ∀ s : Fin (k + 1), StrictPart (m_vec s)) : F :=
          let I : ∀ j : Fin k, StrictPart (h_vec j) :=
            fun j => castPart (by simp [m_vec]) (IJ (Fin.castSucc j))
          let J : StrictPart g := castPart (by simp [m_vec]) (IJ (Fin.last k))
          ∑ E : StrictPart (e i),
            pfaffianList (cauchyPairEntry z) (cauchyVerts (updatePart I i E)) *
              (twoPt (e i) g h_val.1 (castPart (by simp [h_vec]) (I i)) J E : F)
        (piTensorObj F (fun s => StrictPart (m_vec s)) c_theta).t ≠ 0 →
        P_ext.eval (piTensorObj F (fun s => StrictPart (m_vec s)) c_theta) ≤ B_max := by
      intro h_val h_vec m_vec twoPt c_theta hth_ne
      have hhvec_le : ∀ j : Fin k, h_vec j ≤ R_N := fun j => by
        by_cases hj : j = i
        · subst hj; simp only [h_vec, Function.update_self]
          exact le_trans (Nat.le_of_lt_succ h_val.2) hM_le_RN
        · simp only [h_vec, Function.update_of_ne hj]
          change e j ≤ R_coef * N ^ 2
          exact le_trans (he_le j) (Nat.mul_le_mul_right _ (by dsimp only [R_coef, R₀, U_bd]; omega))
      let p : ι := (fun j => ⟨h_vec j, Nat.lt_succ_of_le (hhvec_le j)⟩,
        ⟨g, Nat.lt_succ_of_le hg_le_RN⟩)
      have hP_bd_h : ∀ s : F, (∀ j : Fin k, s ≠ z j) →
          (cauchyTensorObj F (Fin.snoc z s) (Fin.snoc h_vec g)).t ≠ 0 →
          P_ext.eval (cauchyTensorObj F (Fin.snoc z s) (Fin.snoc h_vec g)) ≤ B_uni := by
        intro s hs hne_c
        obtain ⟨heq_p⟩ := hU_iso p s hs
        have hTne : (coordTensor F (dims p) (fun idx => (U_pol p idx).eval s)).t ≠ 0 :=
          heq_p.nonzero_iff.mpr hne_c
        have hpe := hPext_bd p s hs hTne
        rw [(price_eval_congr_iso P_ext heq_p.toIsomorphic hTne).2] at hpe
        have hhbd_le : h_bd p ≤ B_uni := by
          dsimp only [h_bd, B_uni, p]
          have hsum_split : (∑ j : Fin k, lam j * normWidth N (h_vec j) ^ 2) =
              (∑ j ∈ Finset.univ.erase i, lam j * normWidth N (e j) ^ 2) +
                lam i * normWidth N h_val.1 ^ 2 := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), add_comm]
            congr 1
            · exact Finset.sum_congr rfl fun j hj => by simp [h_vec, Finset.ne_of_mem_erase hj]
            · simp [h_vec]
          rw [hsum_split]
          have hwh_le : normWidth N h_val.1 ^ 2 ≤ normWidth N M ^ 2 := by
            unfold normWidth
            have h1 : (h_val.1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.le_of_lt_succ h_val.2
            exact pow_le_pow_left₀ (by positivity)
              (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
                (Real.sqrt_le_sqrt (by linarith)) (le_of_lt hlam_pos)) (le_of_lt hNpos)) 2
          have hmul_i : lam i * normWidth N h_val.1 ^ 2 ≤ lam i * normWidth N M ^ 2 :=
            mul_le_mul_of_nonneg_left hwh_le (le_of_lt (hlam_bd i).1)
          have hmul_N : (N : ℝ) * (B_N + ((∑ j ∈ Finset.univ.erase i, lam j * normWidth N (e j) ^ 2) +
              lam i * normWidth N h_val.1 ^ 2) + μ_max * normWidth N g ^ 2) ≤
              (N : ℝ) * (B_N + (∑ j ∈ Finset.univ.erase i, lam j * normWidth N (e j) ^ 2) +
                lam i * normWidth N M ^ 2 + μ_max * normWidth N g ^ 2) :=
            mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hNpos)
          linarith
        exact le_trans hpe hhbd_le
      have hth_le := theta_h_price_le hk P_ext z hz i e he_even g h_val.1 B_uni hP_bd_h hth_ne
      have hD_le : ((k + 1) * (k + 1) + 1) * (((∑ j : Fin k, h_vec j) + g) / 2) ≤ D_max := by
        apply Nat.mul_le_mul_left
        have hsum_h : ∑ j : Fin k, h_vec j ≤ k * R_N :=
          le_trans (Finset.sum_le_sum fun j _ => hhvec_le j) (by simp)
        have hsum_hg : (∑ j : Fin k, h_vec j) + g ≤ (k + 1) * R_N := by
          calc (∑ j : Fin k, h_vec j) + g ≤ k * R_N + R_N := Nat.add_le_add hsum_h hg_le_RN
            _ = (k + 1) * R_N := by ring
        exact le_trans (Nat.div_le_self _ 2) hsum_hg
      have hlog_le := Real.log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_right hD_le 1 :
        (((((k + 1) * (k + 1) + 1) * (((∑ j : Fin k, h_vec j) + g) / 2) + 1 : ℕ) : ℝ)) ≤
        ((D_max + 1 : ℕ) : ℝ))
      rw [hPext_scale] at hth_le
      have := mul_le_mul_of_nonneg_left hlog_le (le_of_lt H.scale_pos)
      dsimp only [B_max]; linarith
    have hmain := dist_ext_upper_bound hk H P_ext hPext_ext z e he_ne i g hg_dim_pos B_max hTheta_bd
    rw [hPext_scale] at hmain
    have hHe_eq : Price.eval (some H) (cauchyTensorObj F z e) =
        (N : ℝ) * (B_N + ∑ j : Fin k, lam j * normWidth N (e j) ^ 2) := by
      dsimp only [B_N, score]; rw [hprice]; field_simp; ring
    have hsum_e_split : ∑ j : Fin k, lam j * normWidth N (e j) ^ 2 =
        (∑ j ∈ Finset.univ.erase i, lam j * normWidth N (e j) ^ 2) +
          lam i * normWidth N (e i) ^ 2 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), add_comm]
    have hsub : P_ext.dist (Fin.castSucc i) (Fin.last k) * ((lambdaConst - δ_c') * Real.sqrt (N : ℝ)) ≤
        (N : ℝ) * (lam i * (normWidth N M ^ 2 - normWidth N (e i) ^ 2) + μ_max * normWidth N g ^ 2) +
          H.scale * (Real.log (3 * (k : ℝ) * (2 * (R_N : ℝ) + 1)) +
            Real.log ((D_max + 1 : ℕ) : ℝ) + Real.log ((M + 1 : ℕ) : ℝ)) := by
      have hdist_nn := price_dist_nonneg P_ext (Fin.castSucc i) (Fin.last k)
      have h1 := mul_le_mul_of_nonneg_left hg_log' hdist_nn
      rw [hHe_eq, hsum_e_split] at hmain
      dsimp only [B_max, B_uni] at hmain; linarith
    have ⟨hwg_le, hwM⟩ := QN_M_width_diff_le N (e i) g hN1 hg_le
    have hsqN_ge : 3 * C_alg / δ₁ ≤ Real.sqrt (N : ℝ) := by
      apply Real.le_sqrt_of_sq_le
      have hNalg : N_alg ≤ N := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hN
      have hceil := Nat.le_ceil ((3 * C_alg / δ₁) ^ 2)
      have : (N_alg : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNalg
      dsimp only [N_alg] at this; push_cast at this; linarith
    exact QN_dist_budget_le k N R_N D_max M R_coef hN1 hk
      (P_ext.dist (Fin.castSucc i) (Fin.last k)) (normWidth N (e i)) (normWidth N g)
      (normWidth N M ^ 2 - normWidth N (e i) ^ 2) (lam i) μ_max U_bd δ₁ δ_c' S_max K_log δ_log
      C_alg H.scale (price_dist_nonneg P_ext _ _) (by unfold normWidth; positivity) (hu_le i) hU_ge1
      (hlam_bd i).1 (hlam_bd i).2 hμ_pos hδ₁_pos hδc_pos hδc_half (min_le_right _ _)
      H.scale_pos hHscale_le hS_pos rfl (le_max_right _ _) rfl rfl hM_le_RN
      (hN_log N (le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hN))
      rfl hsqN_ge (by unfold normWidth; positivity) hwg_le hwM hsub
  have hPext_X : (X.price hk x).Extends P_ext := by rw [hprice]; exact hPext_ext
  have hbary := hBaryMin X hseg hk x a o ha_pos ho P_ext hPext_X
  have hupper : (1 / 2) * ∑ i : Fin k, a i * P_ext.dist (Fin.castSucc i) (Fin.last k) ^ 2 ≤
      (∑ i : Fin k, lam i * normWidth N (e i) ^ 2) + η := by
    have hterm : ∀ i : Fin k,
        (1 / 2) * (a i * P_ext.dist (Fin.castSucc i) (Fin.last k) ^ 2) ≤
        lam i * normWidth N (e i) ^ 2 + (δ₁ * U_bd + δ₁ ^ 2 * a_max / 2) := by
      intro i
      have hsq : P_ext.dist (Fin.castSucc i) (Fin.last k) ^ 2 ≤
          (2 * lam i * normWidth N (e i) + δ₁) ^ 2 :=
        pow_le_pow_left₀ (price_dist_nonneg P_ext _ _) (hdist_le i) 2
      have hmul := mul_le_mul_of_nonneg_left hsq (by have := ha_pos i; positivity : (0 : ℝ) ≤ (1 / 2) * a i)
      have hexp : (1 / 2) * a i * (2 * lam i * normWidth N (e i) + δ₁) ^ 2 =
          lam i * normWidth N (e i) ^ 2 + δ₁ * normWidth N (e i) + δ₁ ^ 2 * a i / 2 := by
        dsimp only [lam]; have := ne_of_gt (ha_pos i); field_simp; ring
      have h1 : δ₁ * normWidth N (e i) ≤ δ₁ * U_bd :=
        mul_le_mul_of_nonneg_left (hu_le i) (le_of_lt hδ₁_pos)
      have h2 : δ₁ ^ 2 * a i / 2 ≤ δ₁ ^ 2 * a_max / 2 := by
        have := (ha i).2; nlinarith [sq_nonneg δ₁]
      linarith
    calc (1 / 2) * ∑ i : Fin k, a i * P_ext.dist (Fin.castSucc i) (Fin.last k) ^ 2
        = ∑ i : Fin k, (1 / 2) * (a i * P_ext.dist (Fin.castSucc i) (Fin.last k) ^ 2) :=
          Finset.mul_sum _ _ _
      _ ≤ ∑ i : Fin k, (lam i * normWidth N (e i) ^ 2 + (δ₁ * U_bd + δ₁ ^ 2 * a_max / 2)) :=
          Finset.sum_le_sum fun i _ => hterm i
      _ = (∑ i : Fin k, lam i * normWidth N (e i) ^ 2) +
            (k : ℝ) * (δ₁ * U_bd + δ₁ ^ 2 * a_max / 2) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
      _ ≤ (∑ i : Fin k, lam i * normWidth N (e i) ^ 2) + η := by linarith
  linarith

/-! ### Module 6: Theorem 5.2 (telescoping), Smoothed `L¹` barycenter, Corollary 5.3, and `solution` -/

/-- Helper 6a: Extract both width and energy tolerances in Theorem 5.2 from `E - 3η ≤ B_N ≤ E`. -/
private lemma theorem_5_2_extract_bounds {F : Type} [Field F]
    {k : ℕ} (hk : 1 < k) (X : SpectralSpace F) (x : Fin k → X.carrier)
    (Δ₀ a_min a_max ε : ℝ) (hΔ : 0 ≤ Δ₀) (ha_min : 0 < a_min) (ha_le : a_min ≤ a_max) (hε : 0 < ε)
    (hx : ∀ i j : Fin k, dist (x i) (x j) ≤ Δ₀)
    (a : Fin k → ℝ) (ha : ∀ i : Fin k, a_min ≤ a i ∧ a i ≤ a_max)
    (o : X.carrier)
    (ho : ∀ z : X.carrier, ∑ i : Fin k, a i * dist o (x i) ^ 2 ≤
      ∑ i : Fin k, a i * dist z (x i) ^ 2)
    (z : Fin k → F) (N : ℕ) (hN : 1 ≤ N) (e : Fin k → ℕ)
    (he_ne : (cauchyTensorObj F z e).t ≠ 0)
    (hBN_nn : 0 ≤ (X.price hk x).eval (cauchyTensorObj F z e) / (N : ℝ) -
      ∑ i : Fin k, (1 / (2 * a i)) * normWidth N (e i) ^ 2)
    (hBN_le : (X.price hk x).eval (cauchyTensorObj F z e) / (N : ℝ) -
      ∑ i : Fin k, (1 / (2 * a i)) * normWidth N (e i) ^ 2 ≤
      (1 / 2) * ∑ i : Fin k, a i * dist o (x i) ^ 2)
    (hBN_ge :
      let U_bd : ℝ := 2 * a_max * Real.sqrt (k : ℝ) * Δ₀ + 1
      let ε_w : ℝ := min ε (ε * a_min / (2 * (k : ℝ) * U_bd))
      let η : ℝ := min (ε / 6) (ε_w ^ 2 / (6 * a_max))
      (1 / 2) * ∑ i : Fin k, a i * dist o (x i) ^ 2 - 3 * η ≤
        (X.price hk x).eval (cauchyTensorObj F z e) / (N : ℝ) -
          ∑ i : Fin k, (1 / (2 * a i)) * normWidth N (e i) ^ 2) :
    (∀ i : Fin k, |normWidth N (e i) - a i * dist o (x i)| ≤ ε) ∧
    |(X.price hk x).eval (cauchyTensorObj F z e) / (N : ℝ) -
      ∑ i : Fin k, a i * dist o (x i) ^ 2| ≤ ε := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have ha_max_pos : 0 < a_max := lt_of_lt_of_le ha_min ha_le
  have ha_pos : ∀ i : Fin k, 0 < a i := fun i => lt_of_lt_of_le ha_min (ha i).1
  let U_bd : ℝ := 2 * a_max * Real.sqrt (k : ℝ) * Δ₀ + 1
  have hU_ge1 : 1 ≤ U_bd := by
    dsimp only [U_bd]
    have : 0 ≤ 2 * a_max * Real.sqrt (k : ℝ) * Δ₀ := by positivity
    linarith
  have hU_pos : 0 < U_bd := lt_of_lt_of_le zero_lt_one hU_ge1
  let ε_w : ℝ := min ε (ε * a_min / (2 * (k : ℝ) * U_bd))
  have hεw_pos : 0 < ε_w := lt_min hε (by positivity)
  let η : ℝ := min (ε / 6) (ε_w ^ 2 / (6 * a_max))
  let lam (i : Fin k) : ℝ := 1 / (2 * a i)
  let r (i : Fin k) : ℝ := dist o (x i)
  let E : ℝ := (1 / 2) * ∑ i : Fin k, a i * r i ^ 2
  let B_N : ℝ := (X.price hk x).eval (cauchyTensorObj F z e) / (N : ℝ) -
    ∑ i : Fin k, lam i * normWidth N (e i) ^ 2
  let Q_N : ℝ := ∑ i : Fin k, lam i * normWidth N (e i) ^ 2
  have ⟨_, har_le, hu_le, _⟩ :=
    QN_width_and_e_bound hk X x Δ₀ a_min a_max hΔ ha_min ha_le hx a ha o ho z N hN e he_ne hBN_nn
  have hship : B_N ≤ E - ∑ i : Fin k, lam i * (normWidth N (e i) - a i * r i) ^ 2 :=
    (max_score_exists hk X x a o z N hN ha_pos).1 e he_ne
  have hwidth : ∀ i : Fin k, |normWidth N (e i) - a i * r i| ≤ ε_w := by
    intro i
    have hsingle : lam i * (normWidth N (e i) - a i * r i) ^ 2 ≤ 3 * η := by
      have hle_sum := Finset.single_le_sum
        (f := fun j => lam j * (normWidth N (e j) - a j * r j) ^ 2)
        (fun j _ => mul_nonneg (by dsimp only [lam]; have := ha_pos j; positivity) (sq_nonneg _))
        (Finset.mem_univ i)
      dsimp only [B_N, E, lam, r] at hship ⊢; linarith
    have hsq : (normWidth N (e i) - a i * r i) ^ 2 ≤ ε_w ^ 2 := by
      have h2a : 0 < 2 * a i := by have := ha_pos i; linarith
      have hm := mul_le_mul_of_nonneg_left hsingle (le_of_lt h2a)
      have hcan : 2 * a i * (lam i * (normWidth N (e i) - a i * r i) ^ 2) =
          (normWidth N (e i) - a i * r i) ^ 2 := by
        dsimp only [lam]; have := ne_of_gt (ha_pos i); field_simp
      have hη_le : η ≤ ε_w ^ 2 / (6 * a_max) := min_le_right _ _
      have h6a : 6 * a_max * η ≤ ε_w ^ 2 := by rw [le_div_iff₀ (by positivity)] at hη_le; linarith
      have ha_i : a i ≤ a_max := (ha i).2
      have hη_nn : 0 ≤ η := le_of_lt (lt_min (by linarith) (by positivity))
      nlinarith
    calc |normWidth N (e i) - a i * r i|
        = Real.sqrt ((normWidth N (e i) - a i * r i) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt (ε_w ^ 2) := Real.sqrt_le_sqrt hsq
      _ = ε_w := Real.sqrt_sq (le_of_lt hεw_pos)
  have hQ_err : |Q_N - E| ≤ ε / 2 := by
    have hE_as_lam : E = ∑ i : Fin k, lam i * (a i * r i) ^ 2 := by
      dsimp only [E, lam]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have := ne_of_gt (ha_pos i); field_simp
    have hsub_eq : Q_N - E = ∑ i : Fin k, lam i * (normWidth N (e i) - a i * r i) *
        (normWidth N (e i) + a i * r i) := by
      rw [hE_as_lam]; dsimp only [Q_N]; rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hsub_eq]
    calc |∑ i : Fin k, lam i * (normWidth N (e i) - a i * r i) * (normWidth N (e i) + a i * r i)|
        ≤ ∑ i : Fin k, |lam i * (normWidth N (e i) - a i * r i) * (normWidth N (e i) + a i * r i)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin k, (U_bd / a_min) * ε_w := Finset.sum_le_sum fun i _ => by
          have hli_pos : 0 < lam i := by dsimp only [lam]; have := ha_pos i; positivity
          have hli_le : lam i ≤ 1 / (2 * a_min) :=
            one_div_le_one_div_of_le (by linarith) (by have := (ha i).1; linarith)
          have hsum_nn : 0 ≤ normWidth N (e i) + a i * r i := by
            have : 0 ≤ normWidth N (e i) := by unfold normWidth lambdaConst; positivity
            have : 0 ≤ a i * r i := by have := ha_pos i; positivity
            linarith
          have hsum_bd : normWidth N (e i) + a i * r i ≤ 2 * U_bd := by linarith [hu_le i, har_le i]
          rw [abs_mul, abs_mul, abs_of_pos hli_pos, abs_of_nonneg hsum_nn]
          have h1 := mul_le_mul hli_le (hwidth i) (abs_nonneg _) (by positivity)
          have h2 := mul_le_mul h1 hsum_bd hsum_nn (by positivity)
          have hsimp : 1 / (2 * a_min) * ε_w * (2 * U_bd) = (U_bd / a_min) * ε_w := by
            field_simp [ne_of_gt ha_min]
          linarith
      _ = (k : ℝ) * ((U_bd / a_min) * ε_w) := by simp
      _ ≤ ε / 2 := by
          have hεw_le : ε_w ≤ ε * a_min / (2 * (k : ℝ) * U_bd) := min_le_right _ _
          have hmul := mul_le_mul_of_nonneg_left hεw_le (by positivity : (0 : ℝ) ≤ (k : ℝ) * (U_bd / a_min))
          have hsimp : (k : ℝ) * (U_bd / a_min) * (ε * a_min / (2 * (k : ℝ) * U_bd)) = ε / 2 := by
            field_simp [ne_of_gt ha_min, ne_of_gt hk_pos, ne_of_gt hU_pos]
          linarith
  refine ⟨fun i => le_trans (hwidth i) (min_le_left _ _), ?_⟩
  have hsplit : (X.price hk x).eval (cauchyTensorObj F z e) / (N : ℝ) -
      ∑ i : Fin k, a i * dist o (x i) ^ 2 = (B_N - E) + (Q_N - E) := by
    dsimp only [B_N, Q_N, E, r]; ring
  have hB_err : |B_N - E| ≤ ε / 2 := by
    have hη_le : η ≤ ε / 6 := min_le_left _ _
    rw [abs_le]; constructor <;> linarith
  rw [hsplit]
  exact le_trans (abs_add_le _ _) (by linarith)

/-- Theorem 5.2: Exact `L²` Cauchy-pairing energy, proved via telescoping `(M + 1) B_{M + 1} - M B_M`. -/
private lemma theorem_5_2_proof
    (F : Type) [Field F] [IsAlgClosed F]
    (hSync : ∀ {k : ℕ} (hk : 1 < k) (H : ScalePrice F k hk)
      {ι : Type} [Fintype ι] (n : ι → Fin (k + 1) → ℕ)
      (U : ∀ i : ι, (∀ s : Fin (k + 1), Fin (n i s)) → Polynomial F)
      (Ω : Set F), Ωᶜ.Finite → ∀ (h_bd : ι → ℝ),
      let T : ι → F → MME.TensorObj F (k + 1) :=
        fun i s => coordTensor F (n i) (fun idx => (U i idx).eval s)
      (∀ (l : List ι) (s : F), l ≠ [] → s ∈ Ω → (∀ i ∈ l, (T i s).t ≠ 0) →
        Price.betaLower (some H)
          (l.foldr (fun i acc => MME.TensorObj.kron (T i s) acc) MME.TensorObj.oneObj) ≤
          (l.map h_bd).sum) →
      ∃ P_ext : Price F (k + 1) (by omega),
        P_ext.scale = H.scale ∧
        Price.Extends (some H) P_ext ∧
        ∀ (i : ι) (s : F), s ∈ Ω → (T i s).t ≠ 0 → P_ext.eval (T i s) ≤ h_bd i)
    (hBaryMin : ∀ (X : SpectralSpace F) [SquaredMidpointSpace X.carrier],
      SquaredMidpointSpace.seg = X.seg →
      ∀ {k : ℕ} (hk : 1 < k) (x : Fin k → X.carrier) (a : Fin k → ℝ) (o : X.carrier),
        (∀ i : Fin k, 0 < a i) →
        (∀ z : X.carrier, ∑ i : Fin k, a i * dist o (x i) ^ 2 ≤
          ∑ i : Fin k, a i * dist z (x i) ^ 2) →
        ∀ (P_ext : Price F (k + 1) (by omega)),
          (X.price hk x).Extends P_ext →
          ∑ i : Fin k, a i * dist o (x i) ^ 2 ≤
            ∑ i : Fin k, a i * P_ext.dist (Fin.castSucc i) (Fin.last k) ^ 2)
    (k : ℕ) (hk : 1 < k) (Δ₀ a_min a_max ε : ℝ)
    (hΔ : 0 ≤ Δ₀) (ha_min : 0 < a_min) (ha_le : a_min ≤ a_max) (hε : 0 < ε) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧
      ∀ (X : SpectralSpace F) [SquaredMidpointSpace X.carrier],
        SquaredMidpointSpace.seg = X.seg →
        ∀ (x : Fin k → X.carrier), (∀ i j : Fin k, dist (x i) (x j) ≤ Δ₀) →
        ∀ (a : Fin k → ℝ), (∀ i : Fin k, a_min ≤ a i ∧ a i ≤ a_max) →
        ∀ (o : X.carrier),
          (∀ z : X.carrier, ∑ i : Fin k, a i * dist o (x i) ^ 2 ≤
            ∑ i : Fin k, a i * dist z (x i) ^ 2) →
        ∀ (z : Fin k → F), Function.Injective z →
        ∀ (N : ℕ), N₀ ≤ N →
          ∃ e : Fin k → ℕ,
            (cauchyTensorObj F z e).t ≠ 0 ∧
            (∀ i : Fin k, |normWidth N (e i) - a i * dist o (x i)| ≤ ε) ∧
            |(X.price hk x).eval (cauchyTensorObj F z e) / (N : ℝ) -
              ∑ i : Fin k, a i * dist o (x i) ^ 2| ≤ ε := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have ha_max_pos : 0 < a_max := lt_of_lt_of_le ha_min ha_le
  let U_bd : ℝ := 2 * a_max * Real.sqrt (k : ℝ) * Δ₀ + 1
  have hU_ge1 : 1 ≤ U_bd := by
    dsimp only [U_bd]
    have : 0 ≤ 2 * a_max * Real.sqrt (k : ℝ) * Δ₀ := by positivity
    linarith
  have hU_pos : 0 < U_bd := lt_of_lt_of_le zero_lt_one hU_ge1
  let E_max : ℝ := (1 / 2) * (k : ℝ) * a_max * Δ₀ ^ 2 + 1
  let ε_w : ℝ := min ε (ε * a_min / (2 * (k : ℝ) * U_bd))
  have hεw_pos : 0 < ε_w := lt_min hε (by positivity)
  let η : ℝ := min (ε / 6) (ε_w ^ 2 / (6 * a_max))
  have hη_pos : 0 < η := lt_min (by linarith) (by positivity)
  obtain ⟨N₁, hN₁_pos, hQN⟩ := QN_ge_E_sub_eta hSync hBaryMin k hk Δ₀ a_min a_max η hΔ ha_min ha_le hη_pos
  let M₂ : ℕ := max N₁ (Nat.ceil (E_max / η) + 1)
  have hM₂_ge1 : 1 ≤ M₂ := le_trans hN₁_pos (le_max_left _ _)
  let N₀ : ℕ := max M₂ (Nat.ceil ((M₂ : ℝ) * E_max / η) + 1)
  refine ⟨N₀, le_trans hM₂_ge1 (le_max_left _ _), ?_⟩
  intro X instSMS hseg x hx a ha o ho z hz N hN
  have ha_pos : ∀ i : Fin k, 0 < a i := fun i => lt_of_lt_of_le ha_min (ha i).1
  cases hprice : X.price hk x with
  | none =>
    have hdist0 : ∀ i : Fin k, dist o (x i) = 0 := by
      have hx0 : ∀ i : Fin k, dist (x ⟨0, by omega⟩) (x i) = 0 := fun i => by
        rw [← X.price_edge hk x, hprice]; simp [Price.dist, Price.eval]
      have hsum0 : ∑ i : Fin k, a i * dist o (x i) ^ 2 ≤ 0 := by
        have h1 := ho (x ⟨0, by omega⟩)
        have h2 : ∑ i : Fin k, a i * dist (x ⟨0, by omega⟩) (x i) ^ 2 = 0 :=
          Finset.sum_eq_zero fun i _ => by rw [hx0 i]; ring
        linarith
      intro i
      have hterm0 : a i * dist o (x i) ^ 2 = 0 :=
        le_antisymm (le_trans (Finset.single_le_sum (f := fun j => a j * dist o (x j) ^ 2)
            (fun j _ => mul_nonneg (le_of_lt (ha_pos j)) (sq_nonneg _)) (Finset.mem_univ i)) hsum0)
          (mul_nonneg (le_of_lt (ha_pos i)) (sq_nonneg _))
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hterm0).resolve_left (ne_of_gt (ha_pos i)))
    obtain ⟨h0_ne, h0_ev⟩ := cauchy_zero_nonzero_and_price (X.price hk x) z
    rw [hprice] at h0_ev
    refine ⟨fun _ => 0, h0_ne, fun i => ?_, ?_⟩
    · simp [normWidth, hdist0 i, le_of_lt hε]
    · have hsum_z : ∑ i : Fin k, a i * dist o (x i) ^ 2 = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [hdist0 i]; ring
      rw [h0_ev, hsum_z]; simp [le_of_lt hε]
  | some H =>
    let lam (i : Fin k) : ℝ := 1 / (2 * a i)
    let E : ℝ := (1 / 2) * ∑ i : Fin k, a i * dist o (x i) ^ 2
    have hE_le : E ≤ E_max := by
      have h0 := ho (x ⟨0, by omega⟩)
      have h1 : ∑ i : Fin k, a i * dist (x ⟨0, by omega⟩) (x i) ^ 2 ≤ (k : ℝ) * a_max * Δ₀ ^ 2 := by
        calc _ ≤ ∑ _i : Fin k, a_max * Δ₀ ^ 2 := Finset.sum_le_sum fun i _ =>
              mul_le_mul (ha i).2 (pow_le_pow_left₀ dist_nonneg (hx _ i) 2) (sq_nonneg _) (le_of_lt ha_max_pos)
          _ = (k : ℝ) * a_max * Δ₀ ^ 2 := by simp [mul_assoc]
      dsimp only [E, E_max]; linarith
    let score (M : ℕ) (h : Fin k → ℕ) : ℝ :=
      (X.price hk x).eval (cauchyTensorObj F z h) / (M : ℝ) -
        ∑ i : Fin k, lam i * normWidth M (h i) ^ 2
    have hex_M : ∀ M : ℕ, 1 ≤ M → ∃ e : Fin k → ℕ,
        (cauchyTensorObj F z e).t ≠ 0 ∧ 0 ≤ score M e ∧ score M e ≤ E ∧
        (∀ h : Fin k → ℕ, (cauchyTensorObj F z h).t ≠ 0 → score M h ≤ score M e) :=
      fun M hM => (max_score_exists hk X x a o z M hM ha_pos).2
    let e_M (M : ℕ) : Fin k → ℕ :=
      if hM : 1 ≤ M then Classical.choose (hex_M M hM) else fun _ => 0
    have he_M_spec : ∀ M : ℕ, 1 ≤ M →
        (cauchyTensorObj F z (e_M M)).t ≠ 0 ∧ 0 ≤ score M (e_M M) ∧ score M (e_M M) ≤ E ∧
        (∀ h : Fin k → ℕ, (cauchyTensorObj F z h).t ≠ 0 → score M h ≤ score M (e_M M)) := by
      intro M hM
      have heq : e_M M = Classical.choose (hex_M M hM) := dif_pos hM
      exact heq.symm ▸ Classical.choose_spec (hex_M M hM)
    let B (M : ℕ) : ℝ := score M (e_M M)
    let Q (M : ℕ) : ℝ := ∑ i : Fin k, lam i * normWidth M (e_M M i) ^ 2
    have hstep : ∀ M : ℕ, M₂ ≤ M →
        E - 2 * η ≤ ((M + 1 : ℕ) : ℝ) * B (M + 1) - (M : ℝ) * B M := by
      intro M hM
      have hM1 : 1 ≤ M := le_trans hM₂_ge1 hM
      have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
      have hM1pos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
      have ⟨heM_ne, heM_nn, _, heM_max⟩ := he_M_spec M hM1
      have hB_next := (he_M_spec (M + 1) (by omega)).2.2.2 (e_M M) heM_ne
      have hQ_scale : ∑ i : Fin k, lam i * normWidth (M + 1) (e_M M i) ^ 2 =
          ((M : ℝ) / ((M + 1 : ℕ) : ℝ)) ^ 2 * Q M := by
        dsimp only [Q]; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        unfold normWidth; rw [div_pow, div_pow, div_pow]; field_simp [ne_of_gt hMpos, ne_of_gt hM1pos]
      have hHeM : (X.price hk x).eval (cauchyTensorObj F z (e_M M)) = (M : ℝ) * B M + (M : ℝ) * Q M := by
        dsimp only [B, Q, score]; field_simp [ne_of_gt hMpos]; ring
      have htel : ((M : ℝ) / ((M + 1 : ℕ) : ℝ)) * Q M ≤
          ((M + 1 : ℕ) : ℝ) * B (M + 1) - (M : ℝ) * B M := by
        have h1 := mul_le_mul_of_nonneg_left hB_next (le_of_lt hM1pos)
        have h2 : ((M + 1 : ℕ) : ℝ) * score (M + 1) (e_M M) =
            (M : ℝ) * B M + ((M : ℝ) / ((M + 1 : ℕ) : ℝ)) * Q M := by
          dsimp only [score]
          rw [mul_sub, mul_div_cancel₀ _ (ne_of_gt hM1pos), hHeM, hQ_scale]
          have hM1_eq : ((M + 1 : ℕ) : ℝ) = (M : ℝ) + 1 := by push_cast; ring
          field_simp [ne_of_gt hM1pos]; rw [hM1_eq]; ring
        dsimp only [B]; linarith
      have hQM_nn : 0 ≤ Q M := Finset.sum_nonneg fun i _ =>
        mul_nonneg (by dsimp only [lam]; have := ha_pos i; positivity) (sq_nonneg _)
      have hQM_ge : E - η ≤ Q M :=
        hQN X hseg x hx a ha o ho z hz H hprice M (le_trans (le_max_left _ _) hM)
          (e_M M) heM_ne heM_nn heM_max
      by_cases hE_small : E ≤ η
      · have h0 : 0 ≤ ((M : ℝ) / ((M + 1 : ℕ) : ℝ)) * Q M := by positivity
        linarith
      · push Not at hE_small
        have hM_ge_ceil : E_max / η ≤ ((M + 1 : ℕ) : ℝ) := by
          have h1 : Nat.ceil (E_max / η) + 1 ≤ M := le_trans (le_max_right _ _) hM
          have h2 : E_max / η ≤ (Nat.ceil (E_max / η) : ℝ) := Nat.le_ceil _
          have h3 : (Nat.ceil (E_max / η) : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : Nat.ceil (E_max / η) ≤ M + 1)
          linarith
        have herr : (E - η) / ((M + 1 : ℕ) : ℝ) ≤ η := by
          rw [div_le_iff₀ hM1pos]
          have h1 : E_max ≤ η * ((M + 1 : ℕ) : ℝ) := by rw [div_le_iff₀ hη_pos] at hM_ge_ceil; linarith
          linarith
        have hfrac : ((M : ℝ) / ((M + 1 : ℕ) : ℝ)) * (E - η) = (E - η) - (E - η) / ((M + 1 : ℕ) : ℝ) := by
          have hM1_eq : ((M + 1 : ℕ) : ℝ) = (M : ℝ) + 1 := by push_cast; ring
          field_simp [ne_of_gt hM1pos]; rw [hM1_eq]; ring
        have hmul_Q := mul_le_mul_of_nonneg_left hQM_ge (by positivity : (0 : ℝ) ≤ (M : ℝ) / ((M + 1 : ℕ) : ℝ))
        linarith
    have hind : ∀ d : ℕ, (M₂ : ℝ) * B M₂ + (d : ℝ) * (E - 2 * η) ≤
        ((M₂ + d : ℕ) : ℝ) * B (M₂ + d) := by
      intro d
      induction d with
      | zero => simp
      | succ d ih =>
        have h1 := hstep (M₂ + d) (Nat.le_add_right M₂ d)
        have hcast : ((M₂ + (d + 1) : ℕ) : ℝ) = (((M₂ + d) + 1 : ℕ) : ℝ) := by congr 1
        have hB_eq : B (M₂ + (d + 1)) = B ((M₂ + d) + 1) := by congr 1
        have hd_cast : ((d + 1 : ℕ) : ℝ) = (d : ℝ) + 1 := by push_cast; ring
        rw [hcast, hB_eq, hd_cast]; linarith
    have hN_ge_M₂ : M₂ ≤ N := le_trans (le_max_left _ _) hN
    have hN_ge1 : 1 ≤ N := le_trans hM₂_ge1 hN_ge_M₂
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_ge1
    have htel_N := hind (N - M₂)
    rw [Nat.add_sub_of_le hN_ge_M₂] at htel_N
    have hBM₂_nn : 0 ≤ B M₂ := (he_M_spec M₂ hM₂_ge1).2.1
    have hBN_ge : E - 3 * η ≤ B N := by
      rw [Nat.cast_sub hN_ge_M₂] at htel_N
      have hN_ceil : (M₂ : ℝ) * E_max / η ≤ (N : ℝ) := by
        have h1 : Nat.ceil ((M₂ : ℝ) * E_max / η) + 1 ≤ N := le_trans (le_max_right _ _) hN
        have h2 : (M₂ : ℝ) * E_max / η ≤ (Nat.ceil ((M₂ : ℝ) * E_max / η) : ℝ) := Nat.le_ceil _
        have h3 : (Nat.ceil ((M₂ : ℝ) * E_max / η) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : Nat.ceil ((M₂ : ℝ) * E_max / η) ≤ N)
        linarith
      have hM₂_err : (M₂ : ℝ) * E_max ≤ η * (N : ℝ) := by rw [div_le_iff₀ hη_pos] at hN_ceil; linarith
      have h1 : (M₂ : ℝ) * (E - 2 * η) ≤ (M₂ : ℝ) * E_max :=
        mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg M₂)
      have h2 : (N : ℝ) * (E - 3 * η) ≤ (N : ℝ) * B N := by
        have : 0 ≤ (M₂ : ℝ) * B M₂ := mul_nonneg (Nat.cast_nonneg M₂) hBM₂_nn
        linarith
      exact (mul_le_mul_iff_right₀ hNpos).mp h2
    have ⟨he_ne, he_nn, he_leE, _⟩ := he_M_spec N hN_ge1
    have ⟨hw_bd, hen_bd⟩ := theorem_5_2_extract_bounds hk X x Δ₀ a_min a_max ε hΔ ha_min ha_le hε
      hx a ha o ho z N hN_ge1 (e_M N) he_ne he_nn he_leE hBN_ge
    rw [hprice] at hen_bd
    exact ⟨e_M N, he_ne, hw_bd, hen_bd⟩

/-- Single-term strong convexity of `z ↦ √(dist z p ^ 2 + τ ^ 2)` on bounded sets in a
`SquaredMidpointSpace`. -/
private lemma sqrt_dist_sq_strong_convex
    (X : Type) [MetricSpace X] [SquaredMidpointSpace X]
    (p z₁ z₂ : X) (M_dist τ s : ℝ) (hM_pos : 0 < M_dist) (hτ : 0 < τ)
    (hr₁ : dist z₁ p ≤ M_dist) (hr₂ : dist z₂ p ≤ M_dist) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    let M_tau : ℝ := Real.sqrt (M_dist ^ 2 + τ ^ 2)
    Real.sqrt (dist (SquaredMidpointSpace.seg z₁ z₂ s) p ^ 2 + τ ^ 2) ≤
      (1 - s) * Real.sqrt (dist z₁ p ^ 2 + τ ^ 2) +
        s * Real.sqrt (dist z₂ p ^ 2 + τ ^ 2) -
        (τ ^ 2 / (2 * M_tau ^ 3)) * s * (1 - s) * dist z₁ z₂ ^ 2 := by
  intro M_tau
  let r₁ := dist z₁ p; let r₂ := dist z₂ p
  let rs := dist (SquaredMidpointSpace.seg z₁ z₂ s) p; let d := dist z₁ z₂
  let A := Real.sqrt (r₁ ^ 2 + τ ^ 2); let B := Real.sqrt (r₂ ^ 2 + τ ^ 2)
  let Rs := Real.sqrt (rs ^ 2 + τ ^ 2); let S := (1 - s) * A + s * B
  have hMtau_pos : 0 < M_tau := Real.sqrt_pos.mpr (by positivity)
  have hA_pos : 0 < A := Real.sqrt_pos.mpr (by positivity)
  have hB_pos : 0 < B := Real.sqrt_pos.mpr (by positivity)
  have hRs_pos : 0 < Rs := Real.sqrt_pos.mpr (by positivity)
  have hA_le : A ≤ M_tau := Real.sqrt_le_sqrt (by nlinarith [dist_nonneg (x := z₁) (y := p)])
  have hB_le : B ≤ M_tau := Real.sqrt_le_sqrt (by nlinarith [dist_nonneg (x := z₂) (y := p)])
  have hA_sq : A ^ 2 = r₁ ^ 2 + τ ^ 2 := Real.sq_sqrt (by positivity)
  have hB_sq : B ^ 2 = r₂ ^ 2 + τ ^ 2 := Real.sq_sqrt (by positivity)
  have hRs_sq : Rs ^ 2 = rs ^ 2 + τ ^ 2 := Real.sq_sqrt (by positivity)
  have hMtau_sq : M_tau ^ 2 = M_dist ^ 2 + τ ^ 2 := Real.sq_sqrt (by positivity)
  have hr_mul : ∀ r : ℝ, 0 ≤ r → r ≤ M_dist → r * M_tau ≤ M_dist * Real.sqrt (r ^ 2 + τ ^ 2) := by
    intro r hr0 hrM
    have hsq : (r * M_tau) ^ 2 ≤ (M_dist * Real.sqrt (r ^ 2 + τ ^ 2)) ^ 2 := by
      rw [mul_pow, mul_pow, hMtau_sq, Real.sq_sqrt (by positivity)]
      have : r ^ 2 ≤ M_dist ^ 2 := pow_le_pow_left₀ hr0 hrM 2
      nlinarith [sq_nonneg τ]
    calc r * M_tau = Real.sqrt ((r * M_tau) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt ((M_dist * Real.sqrt (r ^ 2 + τ ^ 2)) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = M_dist * Real.sqrt (r ^ 2 + τ ^ 2) := Real.sqrt_sq (by positivity)
  have hAB_diff : (A - B) ^ 2 ≤ (M_dist / M_tau) ^ 2 * d ^ 2 := by
    have hfac : (A - B) * (A + B) = (r₁ - r₂) * (r₁ + r₂) := by nlinarith [hA_sq, hB_sq]
    have hsum_bd : (r₁ + r₂) * M_tau ≤ M_dist * (A + B) := by
      linarith [hr_mul r₁ dist_nonneg hr₁, hr_mul r₂ dist_nonneg hr₂]
    have hratio : (r₁ + r₂) / (A + B) ≤ M_dist / M_tau := by
      rw [div_le_div_iff₀ (by linarith) hMtau_pos]; linarith
    have habs : |A - B| ≤ (M_dist / M_tau) * d := by
      have hAB_eq : A - B = (r₁ - r₂) * ((r₁ + r₂) / (A + B)) := by
        have hne : A + B ≠ 0 := ne_of_gt (by linarith)
        field_simp [hne]; linarith
      rw [hAB_eq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (r₁ + r₂) / (A + B))]
      calc |r₁ - r₂| * ((r₁ + r₂) / (A + B))
          ≤ d * (M_dist / M_tau) := mul_le_mul (abs_dist_sub_le z₁ z₂ p) hratio (by positivity) dist_nonneg
        _ = (M_dist / M_tau) * d := mul_comm _ _
    calc (A - B) ^ 2 = |A - B| ^ 2 := (sq_abs _).symm
      _ ≤ ((M_dist / M_tau) * d) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
      _ = (M_dist / M_tau) ^ 2 * d ^ 2 := mul_pow _ _ 2
  have hrs_conv : rs ^ 2 ≤ (1 - s) * r₁ ^ 2 + s * r₂ ^ 2 - s * (1 - s) * d ^ 2 := by
    have h1 := (squared_midpoint_consequences.1 X).1 z₁ z₂ p s hs0 hs1
    rwa [dist_comm p _, dist_comm p z₁, dist_comm p z₂] at h1
  have hs_nn : 0 ≤ s * (1 - s) := mul_nonneg hs0 (by linarith)
  have hS_sq_ge : Rs ^ 2 + s * (1 - s) * (τ ^ 2 / M_tau ^ 2) * d ^ 2 ≤ S ^ 2 := by
    have hS_exp : S ^ 2 = (1 - s) * A ^ 2 + s * B ^ 2 - s * (1 - s) * (A - B) ^ 2 := by
      dsimp only [S]; ring
    rw [hA_sq, hB_sq] at hS_exp
    have h1_sub : 1 - (M_dist / M_tau) ^ 2 = τ ^ 2 / M_tau ^ 2 := by
      rw [div_pow]; field_simp [ne_of_gt hMtau_pos]; linarith [hMtau_sq]
    have hAB_mul := mul_le_mul_of_nonneg_left hAB_diff hs_nn
    have h1 : s * (1 - s) * d ^ 2 - s * (1 - s) * ((M_dist / M_tau) ^ 2 * d ^ 2) =
        s * (1 - s) * (τ ^ 2 / M_tau ^ 2) * d ^ 2 := by
      calc _ = s * (1 - s) * (1 - (M_dist / M_tau) ^ 2) * d ^ 2 := by ring
        _ = _ := by rw [h1_sub]
    linarith
  have hS_ge_Rs : Rs ≤ S := by
    have h1 : Rs ^ 2 ≤ S ^ 2 := by
      have : 0 ≤ s * (1 - s) * (τ ^ 2 / M_tau ^ 2) * d ^ 2 := by positivity
      linarith
    have hS_nn : 0 ≤ S := by dsimp only [S]; nlinarith
    calc Rs = Real.sqrt (Rs ^ 2) := (Real.sqrt_sq (le_of_lt hRs_pos)).symm
      _ ≤ Real.sqrt (S ^ 2) := Real.sqrt_le_sqrt h1
      _ = S := Real.sqrt_sq hS_nn
  have hS_le_M : S ≤ M_tau := by dsimp only [S]; nlinarith
  have hprod : s * (1 - s) * (τ ^ 2 / M_tau ^ 2) * d ^ 2 ≤ (S - Rs) * (2 * M_tau) := by
    have h1 : (S - Rs) * (S + Rs) = S ^ 2 - Rs ^ 2 := by ring
    have h2 : (S - Rs) * (S + Rs) ≤ (S - Rs) * (2 * M_tau) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  have hdiv : (τ ^ 2 / (2 * M_tau ^ 3)) * s * (1 - s) * d ^ 2 ≤ S - Rs := by
    have h1 : (τ ^ 2 / (2 * M_tau ^ 3)) * s * (1 - s) * d ^ 2 * (2 * M_tau) =
        s * (1 - s) * (τ ^ 2 / M_tau ^ 2) * d ^ 2 := by
      field_simp [ne_of_gt hMtau_pos]
    exact le_of_mul_le_mul_right (by linarith) (by positivity : 0 < 2 * M_tau)
  dsimp only [Rs, S, A, B, rs, r₁, r₂, d] at hdiv; linarith

/-- Smoothed `L¹` barycenter in a `SquaredMidpointSpace`, giving a global minimizer `o_τ` of
`∑ i, u i * √(dist · (x i)^2 + τ^2)` with uniform bounds on the induced `L²` weights `a' i`. -/
private lemma smoothed_l1_barycenter
    (X : Type) [MetricSpace X] [SquaredMidpointSpace X]
    (k : ℕ) (hk : 1 < k) (Δ₀ u_min u_max τ : ℝ)
    (hΔ : 0 ≤ Δ₀) (hu_min : 0 < u_min) (hu_le : u_min ≤ u_max) (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (x : Fin k → X) (hx : ∀ i j : Fin k, dist (x i) (x j) ≤ Δ₀)
    (u : Fin k → ℝ) (hu : ∀ i : Fin k, u_min ≤ u i ∧ u i ≤ u_max) :
    let R_ball : ℝ := ((k : ℝ) * u_max / u_min + 1) * (Δ₀ + 1)
    let M_dist : ℝ := R_ball + Δ₀
    ∃ o_τ : X,
      let a' (i : Fin k) : ℝ := u i / Real.sqrt (dist o_τ (x i) ^ 2 + τ ^ 2)
      (∀ i : Fin k, dist o_τ (x i) ≤ M_dist) ∧
      (∀ i : Fin k, u_min / Real.sqrt (M_dist ^ 2 + τ ^ 2) ≤ a' i ∧ a' i ≤ u_max / τ) ∧
      (∀ z : X, ∑ i : Fin k, a' i * dist o_τ (x i) ^ 2 ≤ ∑ i : Fin k, a' i * dist z (x i) ^ 2) ∧
      (∀ i : Fin k, a' i * dist o_τ (x i) + u_min * τ ^ 2 / (2 * (M_dist ^ 2 + τ ^ 2)) ≤ u i) ∧
      (sInf { r : ℝ | ∃ o' : X, r = ∑ i : Fin k, u i * dist o' (x i) } - τ * (k : ℝ) * u_max ≤
        ∑ i : Fin k, a' i * dist o_τ (x i) ^ 2) := by
  intro R_ball M_dist
  have hu_max_pos : 0 < u_max := lt_of_lt_of_le hu_min hu_le
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hR_pos : 0 < R_ball := by dsimp only [R_ball]; positivity
  have hM_pos : 0 < M_dist := by dsimp only [M_dist]; linarith
  let x0 : X := x ⟨0, by omega⟩
  let C : Set X := Metric.closedBall x0 R_ball
  let V : X → ℝ := fun z => ∑ i : Fin k, u i * Real.sqrt (dist z (x i) ^ 2 + τ ^ 2)
  have hC_ne : C.Nonempty := ⟨x0, Metric.mem_closedBall_self (le_of_lt hR_pos)⟩
  have hC_cl : IsClosed C := Metric.isClosed_closedBall
  have hC_conv : ∀ z₁ ∈ C, ∀ z₂ ∈ C, ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
      SquaredMidpointSpace.seg z₁ z₂ s ∈ C := by
    intro z₁ hz₁ z₂ hz₂ s hs0 hs1
    rw [Metric.mem_closedBall] at hz₁ hz₂ ⊢
    have h1 := (squared_midpoint_consequences.1 X).1 z₁ z₂ x0 s hs0 hs1
    rw [dist_comm x0 z₁, dist_comm x0 z₂, dist_comm x0 _] at h1
    have h2 : dist (SquaredMidpointSpace.seg z₁ z₂ s) x0 ^ 2 ≤ R_ball ^ 2 := by
      have ha : dist z₁ x0 ^ 2 ≤ R_ball ^ 2 := pow_le_pow_left₀ dist_nonneg hz₁ 2
      have hb : dist z₂ x0 ^ 2 ≤ R_ball ^ 2 := pow_le_pow_left₀ dist_nonneg hz₂ 2
      have hsub : 0 ≤ s * (1 - s) * dist z₁ z₂ ^ 2 :=
        mul_nonneg (mul_nonneg hs0 (by linarith)) (sq_nonneg _)
      nlinarith
    calc dist (SquaredMidpointSpace.seg z₁ z₂ s) x0
        = Real.sqrt (dist (SquaredMidpointSpace.seg z₁ z₂ s) x0 ^ 2) := (Real.sqrt_sq dist_nonneg).symm
      _ ≤ Real.sqrt (R_ball ^ 2) := Real.sqrt_le_sqrt h2
      _ = R_ball := Real.sqrt_sq (le_of_lt hR_pos)
  have hV_cont : ContinuousOn V C :=
    (continuous_finsetSum Finset.univ fun i _ =>
      continuous_const.mul (Real.continuous_sqrt.comp (((continuous_id.dist continuous_const).pow 2).add continuous_const))).continuousOn
  have hV_nn : ∀ z ∈ C, 0 ≤ V z := fun z _ =>
    Finset.sum_nonneg fun i _ => mul_nonneg (le_of_lt (lt_of_lt_of_le hu_min (hu i).1)) (Real.sqrt_nonneg _)
  let M_tau : ℝ := Real.sqrt (M_dist ^ 2 + τ ^ 2)
  have hMtau_pos : 0 < M_tau := Real.sqrt_pos.mpr (by positivity)
  let α : ℝ := (k : ℝ) * u_min * τ ^ 2 / (2 * M_tau ^ 3)
  have hα_pos : 0 < α := by dsimp only [α]; positivity
  have hV_strong : ∀ z₁ ∈ C, ∀ z₂ ∈ C, ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
      V (SquaredMidpointSpace.seg z₁ z₂ s) ≤
        (1 - s) * V z₁ + s * V z₂ - α * s * (1 - s) * dist z₁ z₂ ^ 2 := by
    intro z₁ hz₁ z₂ hz₂ s hs0 hs1
    rw [Metric.mem_closedBall] at hz₁ hz₂
    have hterm : ∀ i : Fin k,
        Real.sqrt (dist (SquaredMidpointSpace.seg z₁ z₂ s) (x i) ^ 2 + τ ^ 2) ≤
          (1 - s) * Real.sqrt (dist z₁ (x i) ^ 2 + τ ^ 2) +
            s * Real.sqrt (dist z₂ (x i) ^ 2 + τ ^ 2) -
            (τ ^ 2 / (2 * M_tau ^ 3)) * s * (1 - s) * dist z₁ z₂ ^ 2 := fun i =>
      sqrt_dist_sq_strong_convex X (x i) z₁ z₂ M_dist τ s hM_pos hτ
        (le_trans (dist_triangle z₁ x0 (x i)) (by have := hx ⟨0, by omega⟩ i; dsimp only [M_dist, x0]; linarith))
        (le_trans (dist_triangle z₂ x0 (x i)) (by have := hx ⟨0, by omega⟩ i; dsimp only [M_dist, x0]; linarith))
        hs0 hs1
    dsimp only [V]
    calc ∑ i : Fin k, u i * Real.sqrt (dist (SquaredMidpointSpace.seg z₁ z₂ s) (x i) ^ 2 + τ ^ 2)
        ≤ ∑ i : Fin k, u i * ((1 - s) * Real.sqrt (dist z₁ (x i) ^ 2 + τ ^ 2) +
            s * Real.sqrt (dist z₂ (x i) ^ 2 + τ ^ 2) -
            (τ ^ 2 / (2 * M_tau ^ 3)) * s * (1 - s) * dist z₁ z₂ ^ 2) :=
          Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (hterm i) (le_of_lt (lt_of_lt_of_le hu_min (hu i).1))
      _ = (1 - s) * (∑ i : Fin k, u i * Real.sqrt (dist z₁ (x i) ^ 2 + τ ^ 2)) +
            s * (∑ i : Fin k, u i * Real.sqrt (dist z₂ (x i) ^ 2 + τ ^ 2)) -
            (∑ i : Fin k, u i) * ((τ ^ 2 / (2 * M_tau ^ 3)) * s * (1 - s) * dist z₁ z₂ ^ 2) := by
          simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul]
          congr 1; congr 1
          · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
          · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ (1 - s) * (∑ i : Fin k, u i * Real.sqrt (dist z₁ (x i) ^ 2 + τ ^ 2)) +
            s * (∑ i : Fin k, u i * Real.sqrt (dist z₂ (x i) ^ 2 + τ ^ 2)) -
            α * s * (1 - s) * dist z₁ z₂ ^ 2 := by
          have hsum_u : (k : ℝ) * u_min ≤ ∑ i : Fin k, u i := by
            calc (k : ℝ) * u_min = ∑ _i : Fin k, u_min := by simp
              _ ≤ ∑ i : Fin k, u i := Finset.sum_le_sum fun i _ => (hu i).1
          have hfac_nn : 0 ≤ (τ ^ 2 / (2 * M_tau ^ 3)) * s * (1 - s) * dist z₁ z₂ ^ 2 :=
            mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hs0) (by linarith)) (sq_nonneg _)
          have hmul := mul_le_mul_of_nonneg_right hsum_u hfac_nn
          have hα_eq : (k : ℝ) * u_min * ((τ ^ 2 / (2 * M_tau ^ 3)) * s * (1 - s) * dist z₁ z₂ ^ 2) =
              α * s * (1 - s) * dist z₁ z₂ ^ 2 := by dsimp only [α]; ring
          linarith
  obtain ⟨o_τ, ⟨hoC, hoMinC⟩, _⟩ :=
    (squared_midpoint_consequences.2.1 X).1 C hC_ne hC_cl hC_conv V α hV_cont hV_nn hα_pos hV_strong
  have ho_glob : ∀ z : X, V o_τ ≤ V z := by
    intro z
    by_cases hzC : z ∈ C
    · have h1 := hoMinC z hzC
      have : 0 ≤ α * dist z o_τ ^ 2 := by positivity
      linarith
    · rw [Metric.mem_closedBall, not_le] at hzC
      have hVx0 : V x0 ≤ (k : ℝ) * u_max * (Δ₀ + 1) := by
        calc V x0 ≤ ∑ _i : Fin k, u_max * (Δ₀ + 1) := Finset.sum_le_sum fun i _ => by
              have hsq : Real.sqrt (dist x0 (x i) ^ 2 + τ ^ 2) ≤ Δ₀ + 1 := by
                have hd_sq : dist x0 (x i) ^ 2 ≤ Δ₀ ^ 2 := pow_le_pow_left₀ dist_nonneg (hx ⟨0, by omega⟩ i) 2
                calc Real.sqrt (dist x0 (x i) ^ 2 + τ ^ 2) ≤ Real.sqrt ((Δ₀ + 1) ^ 2) :=
                      Real.sqrt_le_sqrt (by nlinarith)
                  _ = Δ₀ + 1 := Real.sqrt_sq (by linarith)
              exact mul_le_mul (hu i).2 hsq (Real.sqrt_nonneg _) (le_of_lt hu_max_pos)
          _ = (k : ℝ) * u_max * (Δ₀ + 1) := by simp [mul_assoc]
      have hVz : u_min * R_ball < V z := by
        have hsingle : u ⟨0, by omega⟩ * Real.sqrt (dist z x0 ^ 2 + τ ^ 2) ≤ V z :=
          Finset.single_le_sum (f := fun i => u i * Real.sqrt (dist z (x i) ^ 2 + τ ^ 2))
            (fun i _ => mul_nonneg (le_of_lt (lt_of_lt_of_le hu_min (hu i).1)) (Real.sqrt_nonneg _))
            (Finset.mem_univ (⟨0, by omega⟩ : Fin k))
        have hsq : dist z x0 ≤ Real.sqrt (dist z x0 ^ 2 + τ ^ 2) := by
          calc dist z x0 = Real.sqrt (dist z x0 ^ 2) := (Real.sqrt_sq dist_nonneg).symm
            _ ≤ Real.sqrt (dist z x0 ^ 2 + τ ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg τ])
        have h1 : u_min * R_ball < u_min * dist z x0 := mul_lt_mul_of_pos_left hzC hu_min
        have h2 : u_min * dist z x0 ≤ u ⟨0, by omega⟩ * Real.sqrt (dist z x0 ^ 2 + τ ^ 2) :=
          mul_le_mul (hu ⟨0, by omega⟩).1 hsq dist_nonneg (le_of_lt (lt_of_lt_of_le hu_min (hu ⟨0, by omega⟩).1))
        linarith
      have hR_big : (k : ℝ) * u_max * (Δ₀ + 1) ≤ u_min * R_ball := by
        dsimp only [R_ball]; field_simp [ne_of_gt hu_min]; nlinarith
      have ho_x0 : V o_τ ≤ V x0 := by
        have h1 := hoMinC x0 (Metric.mem_closedBall_self (le_of_lt hR_pos))
        have : 0 ≤ α * dist x0 o_τ ^ 2 := by positivity
        linarith
      linarith
  have hρ_le : ∀ i : Fin k, dist o_τ (x i) ≤ M_dist := fun i => by
    rw [Metric.mem_closedBall] at hoC
    exact le_trans (dist_triangle o_τ x0 (x i)) (by have := hx ⟨0, by omega⟩ i; dsimp only [M_dist, x0]; linarith)
  refine ⟨o_τ, hρ_le, fun i => ?_, fun z => ?_, fun i => ?_, ?_⟩
  · have hden_pos : 0 < Real.sqrt (dist o_τ (x i) ^ 2 + τ ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hden_le : Real.sqrt (dist o_τ (x i) ^ 2 + τ ^ 2) ≤ Real.sqrt (M_dist ^ 2 + τ ^ 2) :=
      Real.sqrt_le_sqrt (by nlinarith [hρ_le i, dist_nonneg (x := o_τ) (y := x i)])
    have hden_ge : τ ≤ Real.sqrt (dist o_τ (x i) ^ 2 + τ ^ 2) := by
      calc τ = Real.sqrt (τ ^ 2) := (Real.sqrt_sq (le_of_lt hτ)).symm
        _ ≤ Real.sqrt (dist o_τ (x i) ^ 2 + τ ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg (dist o_τ (x i))])
    exact ⟨le_trans (div_le_div_of_nonneg_left (le_of_lt hu_min) hden_pos hden_le)
        (div_le_div_of_nonneg_right (hu i).1 (le_of_lt hden_pos)),
      le_trans (div_le_div_of_nonneg_right (hu i).2 (le_of_lt hden_pos))
        (div_le_div_of_nonneg_left (le_of_lt hu_max_pos) hτ hden_ge)⟩
  · have hdiff_le : V z - V o_τ ≤ (1 / 2) *
        (∑ i : Fin k, u i / Real.sqrt (dist o_τ (x i) ^ 2 + τ ^ 2) * dist z (x i) ^ 2 -
          ∑ i : Fin k, u i / Real.sqrt (dist o_τ (x i) ^ 2 + τ ^ 2) * dist o_τ (x i) ^ 2) := by
      dsimp only [V]; rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      let A := Real.sqrt (dist o_τ (x i) ^ 2 + τ ^ 2); let B := Real.sqrt (dist z (x i) ^ 2 + τ ^ 2)
      have hA_pos : 0 < A := Real.sqrt_pos.mpr (by positivity)
      have h1 : B - A ≤ (dist z (x i) ^ 2 - dist o_τ (x i) ^ 2) / (2 * A) := by
        rw [le_div_iff₀ (by linarith : 0 < 2 * A)]
        nlinarith [sq_nonneg (B - A), Real.sq_sqrt (by positivity : 0 ≤ dist o_τ (x i) ^ 2 + τ ^ 2),
          Real.sq_sqrt (by positivity : 0 ≤ dist z (x i) ^ 2 + τ ^ 2)]
      have hmul := mul_le_mul_of_nonneg_left h1 (le_of_lt (lt_of_lt_of_le hu_min (hu i).1))
      have hrhs : u i * ((dist z (x i) ^ 2 - dist o_τ (x i) ^ 2) / (2 * A)) =
          (1 / 2) * (u i / A * dist z (x i) ^ 2 - u i / A * dist o_τ (x i) ^ 2) := by ring
      linarith
    linarith [ho_glob z]
  · let A := Real.sqrt (dist o_τ (x i) ^ 2 + τ ^ 2)
    have hA_pos : 0 < A := Real.sqrt_pos.mpr (by positivity)
    have hA_sq : A ^ 2 = dist o_τ (x i) ^ 2 + τ ^ 2 := Real.sq_sqrt (by positivity)
    have hA_le : A ≤ M_tau := Real.sqrt_le_sqrt (by nlinarith [hρ_le i, dist_nonneg (x := o_τ) (y := x i)])
    have hρ_le_A : dist o_τ (x i) ≤ A := by
      calc dist o_τ (x i) = Real.sqrt (dist o_τ (x i) ^ 2) := (Real.sqrt_sq dist_nonneg).symm
        _ ≤ A := Real.sqrt_le_sqrt (by linarith [sq_nonneg τ])
    have hA_sum : A * (A + dist o_τ (x i)) ≤ 2 * (M_dist ^ 2 + τ ^ 2) := by
      have hM_sq : M_tau ^ 2 = M_dist ^ 2 + τ ^ 2 := Real.sq_sqrt (by positivity); nlinarith
    have hgap : τ ^ 2 / (2 * (M_dist ^ 2 + τ ^ 2)) ≤ 1 - dist o_τ (x i) / A := by
      have h1 : 1 - dist o_τ (x i) / A = τ ^ 2 / (A * (A + dist o_τ (x i))) := by
        have hne2 : A + dist o_τ (x i) ≠ 0 := ne_of_gt (by linarith [dist_nonneg (x := o_τ) (y := x i)])
        field_simp [ne_of_gt hA_pos, hne2]; nlinarith [hA_sq]
      rw [h1]
      exact div_le_div_of_nonneg_left (sq_nonneg τ) (by nlinarith [dist_nonneg (x := o_τ) (y := x i)]) hA_sum
    have hmul := mul_le_mul (hu i).1 hgap (by positivity) (le_of_lt (lt_of_lt_of_le hu_min (hu i).1))
    have hleft : u_min * (τ ^ 2 / (2 * (M_dist ^ 2 + τ ^ 2))) = u_min * τ ^ 2 / (2 * (M_dist ^ 2 + τ ^ 2)) := by ring
    have hright : u i * (1 - dist o_τ (x i) / A) = u i - u i / A * dist o_τ (x i) := by ring
    linarith
  · have hbdd : BddBelow { r : ℝ | ∃ o' : X, r = ∑ i : Fin k, u i * dist o' (x i) } :=
      ⟨0, by rintro r ⟨o', rfl⟩; exact Finset.sum_nonneg fun i _ =>
        mul_nonneg (le_of_lt (lt_of_lt_of_le hu_min (hu i).1)) dist_nonneg⟩
    have hinf_le := csInf_le hbdd ⟨o_τ, rfl⟩
    have hdiff : (∑ i : Fin k, u i * dist o_τ (x i)) -
        (∑ i : Fin k, u i / Real.sqrt (dist o_τ (x i) ^ 2 + τ ^ 2) * dist o_τ (x i) ^ 2) ≤
        τ * (k : ℝ) * u_max := by
      rw [← Finset.sum_sub_distrib]
      calc _ ≤ ∑ _i : Fin k, τ * u_max := Finset.sum_le_sum fun i _ => by
              let A := Real.sqrt (dist o_τ (x i) ^ 2 + τ ^ 2)
              have hA_pos : 0 < A := Real.sqrt_pos.mpr (by positivity)
              have hA_sq : A ^ 2 = dist o_τ (x i) ^ 2 + τ ^ 2 := Real.sq_sqrt (by positivity)
              have hA_ge_τ : τ ≤ A := by
                calc τ = Real.sqrt (τ ^ 2) := (Real.sqrt_sq (le_of_lt hτ)).symm
                  _ ≤ A := Real.sqrt_le_sqrt (by linarith [sq_nonneg (dist o_τ (x i))])
              have hρ_le_A : dist o_τ (x i) ≤ A := by
                calc dist o_τ (x i) = Real.sqrt (dist o_τ (x i) ^ 2) := (Real.sqrt_sq dist_nonneg).symm
                  _ ≤ A := Real.sqrt_le_sqrt (by linarith [sq_nonneg τ])
              have h1 : dist o_τ (x i) - dist o_τ (x i) ^ 2 / A ≤ τ := by
                have h2 : A - dist o_τ (x i) ^ 2 / A = τ ^ 2 / A := by
                  field_simp [ne_of_gt hA_pos]; linarith [hA_sq]
                have h3 : τ ^ 2 / A ≤ τ := by rw [div_le_iff₀ hA_pos]; nlinarith
                linarith
              have h2 : u i * dist o_τ (x i) - u i / A * dist o_τ (x i) ^ 2 =
                  u i * (dist o_τ (x i) - dist o_τ (x i) ^ 2 / A) := by ring
              rw [h2]
              have h3 := mul_le_mul_of_nonneg_left h1 (le_of_lt (lt_of_lt_of_le hu_min (hu i).1))
              have h4 := mul_le_mul_of_nonneg_right (hu i).2 (le_of_lt hτ)
              linarith
        _ = τ * (k : ℝ) * u_max := by simp; ring
    linarith

/-- Corollary 5.3: Prescribed `L¹` widths — Bridge 2 input. -/
private lemma corollary_5_3_proof
    (F : Type) [Field F] [IsAlgClosed F]
    (hSync : ∀ {k : ℕ} (hk : 1 < k) (H : ScalePrice F k hk)
      {ι : Type} [Fintype ι] (n : ι → Fin (k + 1) → ℕ)
      (U : ∀ i : ι, (∀ s : Fin (k + 1), Fin (n i s)) → Polynomial F)
      (Ω : Set F), Ωᶜ.Finite → ∀ (h_bd : ι → ℝ),
      let T : ι → F → MME.TensorObj F (k + 1) :=
        fun i s => coordTensor F (n i) (fun idx => (U i idx).eval s)
      (∀ (l : List ι) (s : F), l ≠ [] → s ∈ Ω → (∀ i ∈ l, (T i s).t ≠ 0) →
        Price.betaLower (some H)
          (l.foldr (fun i acc => MME.TensorObj.kron (T i s) acc) MME.TensorObj.oneObj) ≤
          (l.map h_bd).sum) →
      ∃ P_ext : Price F (k + 1) (by omega),
        P_ext.scale = H.scale ∧
        Price.Extends (some H) P_ext ∧
        ∀ (i : ι) (s : F), s ∈ Ω → (T i s).t ≠ 0 → P_ext.eval (T i s) ≤ h_bd i)
    (hBaryMin : ∀ (X : SpectralSpace F) [SquaredMidpointSpace X.carrier],
      SquaredMidpointSpace.seg = X.seg →
      ∀ {k : ℕ} (hk : 1 < k) (x : Fin k → X.carrier) (a : Fin k → ℝ) (o : X.carrier),
        (∀ i : Fin k, 0 < a i) →
        (∀ z : X.carrier, ∑ i : Fin k, a i * dist o (x i) ^ 2 ≤
          ∑ i : Fin k, a i * dist z (x i) ^ 2) →
        ∀ (P_ext : Price F (k + 1) (by omega)),
          (X.price hk x).Extends P_ext →
          ∑ i : Fin k, a i * dist o (x i) ^ 2 ≤
            ∑ i : Fin k, a i * P_ext.dist (Fin.castSucc i) (Fin.last k) ^ 2)
    (k : ℕ) (hk : 1 < k) (Δ₀ u_min u_max ε : ℝ)
    (hΔ : 0 ≤ Δ₀) (hu_min : 0 < u_min) (hu_le : u_min ≤ u_max) (hε : 0 < ε) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧
      ∀ (X : SpectralSpace F) [SquaredMidpointSpace X.carrier],
        SquaredMidpointSpace.seg = X.seg →
        ∀ (x : Fin k → X.carrier), (∀ i j : Fin k, dist (x i) (x j) ≤ Δ₀) →
        ∀ (u : Fin k → ℝ), (∀ i : Fin k, u_min ≤ u i ∧ u i ≤ u_max) →
        ∀ (z : Fin k → F), Function.Injective z →
        ∀ (N : ℕ), N₀ ≤ N →
          let M_bd : ℕ := Nat.ceil (2 * ((N : ℝ) * u_max / lambdaConst) ^ 2)
          let H_set : Finset (Fin k → Fin (M_bd + 1)) :=
            Finset.univ.filter (fun h =>
              (cauchyTensorObj F z (fun i => (h i).1)).t ≠ 0 ∧
              ∀ i : Fin k, normWidth N (h i).1 ≤ u i)
          let A_N : MME.TensorObj F k :=
            (H_set.toList.map (fun h => cauchyTensorObj F z (fun i => (h i).1))).foldr
              MME.TensorObj.add MME.TensorObj.zeroObj
          H_set.Nonempty ∧
          A_N.t ≠ 0 ∧
          |(X.price hk x).eval A_N / (N : ℝ) -
            sInf { r : ℝ | ∃ o' : X.carrier, r = ∑ i : Fin k, u i * dist o' (x i) }| ≤ ε := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hu_max_pos : 0 < u_max := lt_of_lt_of_le hu_min hu_le
  have hlam_pos : 0 < lambdaConst := by unfold lambdaConst; positivity
  let τ : ℝ := min 1 (ε / (2 * (k : ℝ) * u_max))
  have hτ_pos : 0 < τ := lt_min zero_lt_one (by positivity)
  have hτ_le1 : τ ≤ 1 := min_le_left _ _
  have hτ_err : τ * (k : ℝ) * u_max ≤ ε / 2 := by
    have h1 : τ ≤ ε / (2 * (k : ℝ) * u_max) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1; linarith
  let R_ball : ℝ := ((k : ℝ) * u_max / u_min + 1) * (Δ₀ + 1)
  let M_dist : ℝ := R_ball + Δ₀
  have hM_pos : 0 < M_dist := by dsimp only [M_dist, R_ball]; positivity
  let a_min' : ℝ := u_min / Real.sqrt (M_dist ^ 2 + τ ^ 2)
  let a_max' : ℝ := u_max / τ
  have hamin'_pos : 0 < a_min' := by dsimp only [a_min']; positivity
  have ham_le : a_min' ≤ a_max' := by
    have hτ_le_sq : τ ≤ Real.sqrt (M_dist ^ 2 + τ ^ 2) := by
      calc τ = Real.sqrt (τ ^ 2) := (Real.sqrt_sq (le_of_lt hτ_pos)).symm
        _ ≤ Real.sqrt (M_dist ^ 2 + τ ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg M_dist])
    calc a_min' = u_min / Real.sqrt (M_dist ^ 2 + τ ^ 2) := rfl
      _ ≤ u_max / Real.sqrt (M_dist ^ 2 + τ ^ 2) :=
        div_le_div_of_nonneg_right hu_le (Real.sqrt_nonneg _)
      _ ≤ u_max / τ := div_le_div_of_nonneg_left (le_of_lt hu_max_pos) hτ_pos hτ_le_sq
  let gap_τ : ℝ := u_min * τ ^ 2 / (2 * (M_dist ^ 2 + τ ^ 2))
  have hgap_pos : 0 < gap_τ := by dsimp only [gap_τ]; positivity
  let ε' : ℝ := min (ε / 2) gap_τ
  have hε'_pos : 0 < ε' := lt_min (by linarith) hgap_pos
  obtain ⟨N_lo, hN_lo_pos, h52⟩ :=
    theorem_5_2_proof F hSync hBaryMin k hk Δ₀ a_min' a_max' ε' hΔ hamin'_pos ham_le hε'_pos
  let K_u : ℝ := max 1 (2 * (u_max / lambdaConst) ^ 2 + 2)
  have hKu_ge1 : 1 ≤ K_u := le_max_left _ _
  let S_max : ℝ := (k : ℝ) * Δ₀ + 1
  let δ_u : ℝ := ε / ((k : ℝ) * S_max)
  have hδu_pos : 0 < δ_u := by dsimp only [δ_u, S_max]; positivity
  obtain ⟨N_up, hN_up_pos, hN_up⟩ := log_div_sqrt_le K_u δ_u hKu_ge1 hδu_pos
  let N₀ : ℕ := max N_lo N_up
  refine ⟨N₀, le_trans hN_lo_pos (le_max_left _ _), ?_⟩
  intro X instSMS hseg x hx u hu z hz N hN M_bd H_set A_N
  have hN1 : 1 ≤ N := le_trans (le_trans hN_lo_pos (le_max_left _ _)) hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hsqN_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
  -- Lower bound via `smoothed_l1_barycenter` + `theorem_5_2_proof`
  obtain ⟨o_τ, _, ha'_bd, ha'_min, ha'_gap, ha'_inf⟩ :=
    smoothed_l1_barycenter X.carrier k hk Δ₀ u_min u_max τ hΔ hu_min hu_le hτ_pos hτ_le1 x hx u hu
  let a' (i : Fin k) : ℝ := u i / Real.sqrt (dist o_τ (x i) ^ 2 + τ ^ 2)
  obtain ⟨e, he_ne, he_w, he_en⟩ :=
    h52 X hseg x hx a' ha'_bd o_τ ha'_min z hz N (le_trans (le_max_left _ _) hN)
  have he_le_u : ∀ i : Fin k, normWidth N (e i) ≤ u i := by
    intro i
    have h1 := (abs_le.mp (he_w i)).2
    have h2 : ε' ≤ gap_τ := min_le_right _ _
    have h3 := ha'_gap i
    dsimp only [a', gap_τ] at h1 h2 h3 ⊢
    linarith
  have he_le_Mbd : ∀ i : Fin k, e i ≤ M_bd := by
    intro i
    have hw : normWidth N (e i) ≤ u_max := le_trans (he_le_u i) (hu i).2
    unfold normWidth at hw
    rw [div_le_iff₀ hNpos] at hw
    have hsq : Real.sqrt ((e i : ℝ) / 2) ≤ (N : ℝ) * u_max / lambdaConst := by
      rw [le_div_iff₀ hlam_pos]; linarith
    have hdiv : (e i : ℝ) / 2 ≤ ((N : ℝ) * u_max / lambdaConst) ^ 2 := by
      calc (e i : ℝ) / 2 = Real.sqrt ((e i : ℝ) / 2) ^ 2 := (Real.sq_sqrt (by positivity)).symm
        _ ≤ ((N : ℝ) * u_max / lambdaConst) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsq 2
    have hreal : (e i : ℝ) ≤ (M_bd : ℝ) := le_trans (by linarith) (Nat.le_ceil _)
    exact_mod_cast hreal
  let e_fin : Fin k → Fin (M_bd + 1) := fun i => ⟨e i, Nat.lt_succ_of_le (he_le_Mbd i)⟩
  have he_mem : e_fin ∈ H_set := Finset.mem_filter.mpr ⟨Finset.mem_univ _, he_ne, he_le_u⟩
  have hH_ne : H_set.Nonempty := ⟨e_fin, he_mem⟩
  have hmem_list : cauchyTensorObj F z e ∈
      H_set.toList.map (fun h => cauchyTensorObj F z (fun i => (h i).1)) :=
    List.mem_map.mpr ⟨e_fin, Finset.mem_toList.mpr he_mem, rfl⟩
  have hrest_e : MME.TensorObj.Restrict (cauchyTensorObj F z e) A_N :=
    list_foldr_add_restrict_mem (by omega : 0 < k) hmem_list
  have hAN_ne : A_N.t ≠ 0 := restrict_nonzero hrest_e he_ne
  have hlo : sInf { r : ℝ | ∃ o' : X.carrier, r = ∑ i : Fin k, u i * dist o' (x i) } - ε ≤
      (X.price hk x).eval A_N / (N : ℝ) := by
    have hmono := price_eval_mono (X.price hk x) hrest_e he_ne
    have hdiv_mono : (X.price hk x).eval (cauchyTensorObj F z e) / (N : ℝ) ≤
        (X.price hk x).eval A_N / (N : ℝ) := div_le_div_of_nonneg_right hmono (le_of_lt hNpos)
    have h1 := (abs_le.mp he_en).1
    have h2 : ε' ≤ ε / 2 := min_le_left _ _
    linarith
  -- Upper bound via `list_foldr_add_price_le` + `shipping_bound_piTensorObj`
  have hup_o' : ∀ o' : X.carrier,
      (X.price hk x).eval A_N / (N : ℝ) - ε ≤ ∑ i : Fin k, u i * dist o' (x i) := by
    intro o'
    let L_A := H_set.toList.map (fun h => cauchyTensorObj F z (fun i => (h i).1))
    have hL_len : 0 < L_A.length := by
      simp only [L_A, List.length_map, Finset.length_toList]; exact hH_ne.card_pos
    have hL_bd : ∀ T ∈ L_A, T.t ≠ 0 →
        (X.price hk x).eval T ≤ (N : ℝ) * ∑ i : Fin k, u i * dist o' (x i) := by
      intro T hT hTne
      rcases List.mem_map.mp hT with ⟨h_fin, hh_mem, rfl⟩
      have hh_w := (Finset.mem_filter.mp (Finset.mem_toList.mp hh_mem)).2.2
      have hiso := cauchyTensorObj_equiv_piTensorObj z (fun i => (h_fin i).1)
      have h1 := shipping_bound_piTensorObj hk X x o' (fun i => StrictPart (h_fin i).1)
        (fun I => pfaffianList (cauchyPairEntry z) (cauchyVerts I)) (hiso.nonzero_iff.mp hTne)
      rw [← (price_eval_congr_iso (X.price hk x) hiso.toIsomorphic hTne).2] at h1
      rw [Finset.mul_sum]
      refine le_trans h1 (Finset.sum_le_sum fun i _ => ?_)
      have hdim := lambda_dim_growth.1 (h_fin i).1
      have hcard : (Fintype.card (StrictPart (h_fin i).1) : ℝ) = (strictPartDim (h_fin i).1 : ℝ) := rfl
      rw [hcard]
      have hw : normWidth N (h_fin i).1 * (N : ℝ) = lambdaConst * Real.sqrt (((h_fin i).1 : ℝ) / 2) := by
        unfold normWidth; exact div_mul_cancel₀ _ (ne_of_gt hNpos)
      have h2 : dist o' (x i) * Real.log (strictPartDim (h_fin i).1 : ℝ) ≤
          dist o' (x i) * (normWidth N (h_fin i).1 * (N : ℝ)) := by
        rw [hw]; exact mul_le_mul_of_nonneg_left hdim dist_nonneg
      have h3 : dist o' (x i) * (normWidth N (h_fin i).1 * (N : ℝ)) ≤
          dist o' (x i) * (u i * (N : ℝ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hh_w i) (le_of_lt hNpos)) dist_nonneg
      linarith
    have hL_ne : L_A ≠ [] := List.ne_nil_of_length_pos hL_len
    have hL_all : ∀ T ∈ L_A, T.t ≠ 0 ∧ (X.price hk x).eval T ≤ (N : ℝ) * ∑ i : Fin k, u i * dist o' (x i) := by
      intro T hT
      have hTne : T.t ≠ 0 := by
        rcases List.mem_map.mp hT with ⟨h_fin, hh_mem, rfl⟩
        exact (Finset.mem_filter.mp (Finset.mem_toList.mp hh_mem)).2.1
      exact ⟨hTne, hL_bd T hT hTne⟩
    have hadd := (list_foldr_add_price_le (X.price hk x) L_A hL_ne
      ((N : ℝ) * ∑ i : Fin k, u i * dist o' (x i)) hL_all).2
    have hscale_le : (X.price hk x).scale ≤ S_max := by
      have hsc := price_scale_le_sum_dist (X.price hk x)
      have hsum : ∑ j ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin k),
          (X.price hk x).dist ⟨0, by omega⟩ j ≤ (k : ℝ) * Δ₀ := by
        calc _ ≤ ∑ j ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin k), Δ₀ :=
              Finset.sum_le_sum fun j _ => by rw [X.price_edge hk x]; exact hx _ j
          _ ≤ ∑ _j : Fin k, Δ₀ :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun _ _ _ => hΔ)
          _ = (k : ℝ) * Δ₀ := by simp
      dsimp only [S_max]; linarith
    have hcard_le : (L_A.length : ℝ) ≤ (K_u * (N : ℝ) ^ 2) ^ k := by
      have h1 : L_A.length ≤ (M_bd + 1) ^ k := by
        have hsub : H_set.card ≤ (Finset.univ : Finset (Fin k → Fin (M_bd + 1))).card :=
          Finset.card_le_card (Finset.subset_univ _)
        simpa [L_A, Fintype.card_fun, Fintype.card_fin] using hsub
      have hM_le : ((M_bd + 1 : ℕ) : ℝ) ≤ K_u * (N : ℝ) ^ 2 := by
        have hceil_lt : (M_bd : ℝ) < 2 * ((N : ℝ) * u_max / lambdaConst) ^ 2 + 1 :=
          Nat.ceil_lt_add_one (by positivity)
        have hNsq1 : (1 : ℝ) ≤ (N : ℝ) ^ 2 := by
          have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
          nlinarith
        have hKu_def : 2 * (u_max / lambdaConst) ^ 2 + 2 ≤ K_u := le_max_right _ _
        have hrew : 2 * ((N : ℝ) * u_max / lambdaConst) ^ 2 = 2 * (u_max / lambdaConst) ^ 2 * (N : ℝ) ^ 2 := by ring
        push_cast; nlinarith
      calc (L_A.length : ℝ) ≤ ((M_bd + 1 : ℕ) : ℝ) ^ k := by exact_mod_cast h1
        _ ≤ (K_u * (N : ℝ) ^ 2) ^ k := pow_le_pow_left₀ (by positivity) hM_le k
    have hlog_le : Real.log (L_A.length : ℝ) ≤ (k : ℝ) * Real.log (K_u * (N : ℝ) ^ 2) := by
      calc Real.log (L_A.length : ℝ)
          ≤ Real.log ((K_u * (N : ℝ) ^ 2) ^ k) := Real.log_le_log (by exact_mod_cast hL_len) hcard_le
        _ = (k : ℝ) * Real.log (K_u * (N : ℝ) ^ 2) := Real.log_pow _ _
    have hlog_err : (X.price hk x).scale * Real.log (L_A.length : ℝ) / (N : ℝ) ≤ ε := by
      have h1 := hN_up N (le_trans (le_max_right _ _) hN)
      have hsq_le_N : Real.sqrt (N : ℝ) ≤ (N : ℝ) := by
        have hN1_r : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
        calc Real.sqrt (N : ℝ) ≤ Real.sqrt ((N : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
          _ = (N : ℝ) := Real.sqrt_sq (le_of_lt hNpos)
      have hlog_nn : 0 ≤ Real.log (K_u * (N : ℝ) ^ 2) := by
        apply Real.log_nonneg
        have hNsq1 : (1 : ℝ) ≤ (N : ℝ) ^ 2 := by
          have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
          nlinarith
        nlinarith
      have hdiv_N : Real.log (K_u * (N : ℝ) ^ 2) / (N : ℝ) ≤ δ_u :=
        le_trans (div_le_div_of_nonneg_left hlog_nn hsqN_pos hsq_le_N) h1
      have hmul1 : (X.price hk x).scale * Real.log (L_A.length : ℝ) ≤
          S_max * ((k : ℝ) * Real.log (K_u * (N : ℝ) ^ 2)) := by
        have ha := mul_le_mul_of_nonneg_left hlog_le (price_scale_nonneg (X.price hk x))
        have hb := mul_le_mul_of_nonneg_right hscale_le (by positivity : 0 ≤ (k : ℝ) * Real.log (K_u * (N : ℝ) ^ 2))
        linarith
      have hmul2 : (X.price hk x).scale * Real.log (L_A.length : ℝ) / (N : ℝ) ≤
          (k : ℝ) * S_max * (Real.log (K_u * (N : ℝ) ^ 2) / (N : ℝ)) := by
        have h1' := div_le_div_of_nonneg_right hmul1 (le_of_lt hNpos)
        have h2' : S_max * ((k : ℝ) * Real.log (K_u * (N : ℝ) ^ 2)) / (N : ℝ) =
            (k : ℝ) * S_max * (Real.log (K_u * (N : ℝ) ^ 2) / (N : ℝ)) := by ring
        linarith
      have hmul3 : (k : ℝ) * S_max * (Real.log (K_u * (N : ℝ) ^ 2) / (N : ℝ)) ≤ (k : ℝ) * S_max * δ_u :=
        mul_le_mul_of_nonneg_left hdiv_N (by dsimp only [S_max]; positivity)
      have hsimp : (k : ℝ) * S_max * δ_u = ε := by
        dsimp only [δ_u]
        have hS_pos : 0 < S_max := by dsimp only [S_max]; positivity
        field_simp [ne_of_gt hk_pos, ne_of_gt hS_pos]
      linarith
    have hdiv_add := div_le_div_of_nonneg_right hadd (le_of_lt hNpos)
    rw [add_div, mul_div_cancel_left₀ _ (ne_of_gt hNpos)] at hdiv_add
    linarith
  have hup : (X.price hk x).eval A_N / (N : ℝ) - ε ≤
      sInf { r : ℝ | ∃ o' : X.carrier, r = ∑ i : Fin k, u i * dist o' (x i) } := by
    apply le_csInf
    · exact ⟨∑ i : Fin k, u i * dist (x ⟨0, by omega⟩) (x i), ⟨x ⟨0, by omega⟩, rfl⟩⟩
    · rintro r ⟨o', rfl⟩; exact hup_o' o'
  refine ⟨hH_ne, hAN_ne, abs_le.mpr ⟨by linarith, by linarith⟩⟩

end Helpers
end SimpleOmega94

/-! ## Final Top-Level Solution Theorem (matching `SimpleOmega94.cauchy_l2_and_l1_energy`) -/

open SimpleOmega94 in
theorem solution
    (F : Type) [Field F] [IsAlgClosed F]
    (hSync : ∀ {k : ℕ} (hk : 1 < k) (H : ScalePrice F k hk)
      {ι : Type} [Fintype ι] (n : ι → Fin (k + 1) → ℕ)
      (U : ∀ i : ι, (∀ s : Fin (k + 1), Fin (n i s)) → Polynomial F)
      (Ω : Set F), Ωᶜ.Finite → ∀ (h_bd : ι → ℝ),
      let T : ι → F → MME.TensorObj F (k + 1) :=
        fun i s => coordTensor F (n i) (fun idx => (U i idx).eval s)
      (∀ (l : List ι) (s : F), l ≠ [] → s ∈ Ω → (∀ i ∈ l, (T i s).t ≠ 0) →
        Price.betaLower (some H)
          (l.foldr (fun i acc => MME.TensorObj.kron (T i s) acc) MME.TensorObj.oneObj) ≤
          (l.map h_bd).sum) →
      ∃ P_ext : Price F (k + 1) (by omega),
        P_ext.scale = H.scale ∧
        Price.Extends (some H) P_ext ∧
        ∀ (i : ι) (s : F), s ∈ Ω → (T i s).t ≠ 0 → P_ext.eval (T i s) ≤ h_bd i)
    (hBaryMin : ∀ (X : SpectralSpace F) [SquaredMidpointSpace X.carrier],
      SquaredMidpointSpace.seg = X.seg →
      ∀ {k : ℕ} (hk : 1 < k) (x : Fin k → X.carrier) (a : Fin k → ℝ) (o : X.carrier),
        (∀ i : Fin k, 0 < a i) →
        (∀ z : X.carrier, ∑ i : Fin k, a i * dist o (x i) ^ 2 ≤
          ∑ i : Fin k, a i * dist z (x i) ^ 2) →
        ∀ (P_ext : Price F (k + 1) (by omega)),
          (X.price hk x).Extends P_ext →
          ∑ i : Fin k, a i * dist o (x i) ^ 2 ≤
            ∑ i : Fin k, a i * P_ext.dist (Fin.castSucc i) (Fin.last k) ^ 2) :
    -- (1) Theorem 5.2: Exact L² Cauchy-pairing energy
    (∀ (k : ℕ) (hk : 1 < k) (Δ₀ a_min a_max ε : ℝ),
      0 ≤ Δ₀ → 0 < a_min → a_min ≤ a_max → 0 < ε →
      ∃ N₀ : ℕ, 1 ≤ N₀ ∧
        ∀ (X : SpectralSpace F) [SquaredMidpointSpace X.carrier],
          SquaredMidpointSpace.seg = X.seg →
          ∀ (x : Fin k → X.carrier), (∀ i j : Fin k, dist (x i) (x j) ≤ Δ₀) →
          ∀ (a : Fin k → ℝ), (∀ i : Fin k, a_min ≤ a i ∧ a i ≤ a_max) →
          ∀ (o : X.carrier),
            (∀ z : X.carrier, ∑ i : Fin k, a i * dist o (x i) ^ 2 ≤
              ∑ i : Fin k, a i * dist z (x i) ^ 2) →
          ∀ (z : Fin k → F), Function.Injective z →
          ∀ (N : ℕ), N₀ ≤ N →
            ∃ e : Fin k → ℕ,
              (cauchyTensorObj F z e).t ≠ 0 ∧
              (∀ i : Fin k, |normWidth N (e i) - a i * dist o (x i)| ≤ ε) ∧
              |(X.price hk x).eval (cauchyTensorObj F z e) / (N : ℝ) -
                ∑ i : Fin k, a i * dist o (x i) ^ 2| ≤ ε) ∧
    -- (2) Corollary 5.3: Prescribed L¹ widths (Bridge 2 input)
    (∀ (k : ℕ) (hk : 1 < k) (Δ₀ u_min u_max ε : ℝ),
      0 ≤ Δ₀ → 0 < u_min → u_min ≤ u_max → 0 < ε →
      ∃ N₀ : ℕ, 1 ≤ N₀ ∧
        ∀ (X : SpectralSpace F) [SquaredMidpointSpace X.carrier],
          SquaredMidpointSpace.seg = X.seg →
          ∀ (x : Fin k → X.carrier), (∀ i j : Fin k, dist (x i) (x j) ≤ Δ₀) →
          ∀ (u : Fin k → ℝ), (∀ i : Fin k, u_min ≤ u i ∧ u i ≤ u_max) →
          ∀ (z : Fin k → F), Function.Injective z →
          ∀ (N : ℕ), N₀ ≤ N →
            let M_bd : ℕ := Nat.ceil (2 * ((N : ℝ) * u_max / lambdaConst) ^ 2)
            let H_set : Finset (Fin k → Fin (M_bd + 1)) :=
              Finset.univ.filter (fun h =>
                (cauchyTensorObj F z (fun i => (h i).1)).t ≠ 0 ∧
                ∀ i : Fin k, normWidth N (h i).1 ≤ u i)
            let A_N : MME.TensorObj F k :=
              (H_set.toList.map (fun h => cauchyTensorObj F z (fun i => (h i).1))).foldr
                MME.TensorObj.add MME.TensorObj.zeroObj
            H_set.Nonempty ∧
            A_N.t ≠ 0 ∧
            |(X.price hk x).eval A_N / (N : ℝ) -
              sInf { r : ℝ | ∃ o' : X.carrier, r = ∑ i : Fin k, u i * dist o' (x i) }| ≤ ε) :=
  ⟨theorem_5_2_proof F hSync hBaryMin, corollary_5_3_proof F hSync hBaryMin⟩
