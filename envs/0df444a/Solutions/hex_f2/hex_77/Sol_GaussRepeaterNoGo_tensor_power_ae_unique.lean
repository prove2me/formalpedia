-- Prove2me | solution 1 for GaussRepeaterNoGo.tensor_power_ae_unique
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T09:12:09.622032+00:00
-- url     : https://prove2.me/submissions/d20585e1-e11c-43d0-8ae9-6fa04285f9b5

import Mathlib
import Definitions.hex_8d.hex_51.Def_GaussRepeaterNoGo_Capacity

open MeasureTheory Matrix
open QAlgorithms.Papers.Independent.Dependency50.P33 (IsDensity tensorApply)
open QAlgorithms.Papers.Independent.Support50.P14 (OscillatorKernel)

open scoped ENNReal ComplexOrder
open Matrix
open QAlgorithms.RealRegisters (Hilbert)
open QAlgorithms.Papers.Independent.Dependency50.P33 (IsTraceClass IsDensity NuclearExpansion tensorApply IsTraceClassChannel State)

namespace GaussRepeaterNoGo.BlockVerification

private theorem realTwo : 0 < (2 : ℝ≥0∞).toReal := by norm_num

private def restrictVector {I J : Type} (e : J → I) (he : Function.Injective e) (v : Hilbert I) : Hilbert J :=
  ⟨fun j => v (e j), (memℓp_gen_iff realTwo).mpr (((memℓp_gen_iff realTwo).mp v.property).comp_injective he)⟩

private theorem norm_restrictVector {I J : Type} (e : J → I) (he : Function.Injective e) (v : Hilbert I) :
    ‖restrictVector e he v‖ ≤ ‖v‖ := by
  apply lp.norm_le_of_tsum_le realTwo (norm_nonneg v)
  rw [lp.norm_rpow_eq_tsum realTwo v]
  have hs := (memℓp_gen_iff realTwo).mp v.property
  exact (hs.comp_injective he).tsum_le_tsum_of_inj e he (fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) (fun _ => le_rfl) hs

/-- A rectangular corner with injective row and column maps is trace class. -/
theorem traceClass_corner {I J : Type} {X : Matrix I I ℂ} (hX : IsTraceClass X)
    (e f : J → I) (he : Function.Injective e) (hf : Function.Injective f) : IsTraceClass (X.submatrix e f) := by
  obtain ⟨R⟩ := hX
  refine ⟨⟨fun n => restrictVector e he (R.left n), fun n => restrictVector f hf (R.right n), ?_, ?_⟩⟩
  · apply Summable.of_nonneg_of_le (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)) _ R.summable
    intro n
    exact mul_le_mul (norm_restrictVector e he (R.left n)) (norm_restrictVector f hf (R.right n))
      (norm_nonneg _) (norm_nonneg _)
  · intro i j
    exact R.coefficients (e i) (f j)

private theorem coefficients_abs_summable {I : Type} {X : Matrix I I ℂ} (R : NuclearExpansion X) (i j : I) :
    Summable (fun n => ‖R.left n i * star (R.right n j)‖) := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) R.summable
  rw [norm_mul, norm_star]
  exact mul_le_mul (lp.norm_apply_le_norm (by norm_num) (R.left n) i)
    (lp.norm_apply_le_norm (by norm_num) (R.right n) j) (norm_nonneg _) (norm_nonneg _)

theorem traceClass_scalar {I : Type} (c : ℂ) {X : Matrix I I ℂ} (hX : IsTraceClass X) : IsTraceClass (c • X) := by
  obtain ⟨R⟩ := hX
  refine ⟨⟨fun n => c • R.left n, R.right, ?_, ?_⟩⟩
  · simpa only [norm_smul, mul_assoc] using R.summable.mul_left ‖c‖
  · intro i j
    simp only [Matrix.smul_apply, smul_eq_mul, lp.coeFn_smul, Pi.smul_apply, R.coefficients, mul_assoc]
    rw [tsum_mul_left]

set_option maxHeartbeats 1400000 in
theorem traceClass_add {I : Type} {X Y : Matrix I I ℂ} (hX : IsTraceClass X) (hY : IsTraceClass Y) :
    IsTraceClass (X + Y) := by
  obtain ⟨R⟩ := hX
  obtain ⟨S⟩ := hY
  let e := Equiv.natSumNatEquivNat
  refine ⟨⟨fun n => Sum.elim R.left S.left (e.symm n), fun n => Sum.elim R.right S.right (e.symm n), ?_, ?_⟩⟩
  · let a : ℕ ⊕ ℕ → ℝ := fun n => ‖Sum.elim R.left S.left n‖ * ‖Sum.elim R.right S.right n‖
    have ha : Summable a := Summable.sum a R.summable S.summable
    change Summable (a ∘ e.symm)
    exact (e.symm.summable_iff).mpr ha
  · intro i j
    rw [← e.tsum_eq]
    simp only [Equiv.symm_apply_apply, Matrix.add_apply, R.coefficients, S.coefficients]
    let a : ℕ ⊕ ℕ → ℂ := fun n => Sum.elim R.left S.left n i * star (Sum.elim R.right S.right n j)
    have hR : Summable (a ∘ Sum.inl) := (coefficients_abs_summable R i j).of_norm
    have hS : Summable (a ∘ Sum.inr) := (coefficients_abs_summable S i j).of_norm
    exact (Summable.tsum_sum hR hS).symm

theorem traceClass_zero {I : Type} : IsTraceClass (0 : Matrix I I ℂ) := by
  refine ⟨⟨fun _ => 0, fun _ => 0, ?_, ?_⟩⟩ <;> simp

theorem traceClass_single {I : Type} [DecidableEq I] (u v : I) (a : ℂ) :
    IsTraceClass (Matrix.single u v a) := by
  let b : Hilbert I := lp.single 2 u a
  let c : Hilbert I := lp.single 2 v 1
  refine ⟨⟨fun n => if n = 0 then b else 0, fun n => if n = 0 then c else 0, ?_, ?_⟩⟩
  · apply summable_of_hasFiniteSupport
    apply Set.Finite.subset (Set.finite_singleton 0)
    intro n hn
    by_contra! h0
    have hn0 : n ≠ 0 := by simpa using h0
    exact hn (by simp [hn0])
  · intro i j
    rw [tsum_eq_single 0 (fun n hn => by simp [hn])]
    by_cases hi : i = u
    · subst i
      by_cases hj : j = v
      · subst j
        simp [Matrix.single_apply, b, c]
      · simp [Matrix.single_apply, b, c, hj, Ne.symm hj]
    · by_cases hj : j = v
      · subst j
        simp [Matrix.single_apply, b, c, hi, Ne.symm hi]
      · simp [Matrix.single_apply, b, c, hi, Ne.symm hi, hj, Ne.symm hj]

theorem traceClass_sum {A I : Type} (s : Finset A) (M : A → Matrix I I ℂ)
    (h : ∀ a ∈ s, IsTraceClass (M a)) : IsTraceClass (∑ a ∈ s, M a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (traceClass_zero (I := I))
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact traceClass_add (h a (Finset.mem_insert_self _ _)) (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

set_option maxHeartbeats 1400000 in
private theorem tensorVector_summable {I J : Type} (u : Hilbert I) (v : Hilbert J) :
    Summable (fun p : I × J => ‖u p.1 * v p.2‖ ^ (2 : ℝ≥0∞).toReal) := by
  simp_rw [norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
  have hU : Summable (fun i : I => ‖u i‖ ^ (2 : ℝ≥0∞).toReal) := (memℓp_gen_iff realTwo).mp u.property
  have hV : Summable (fun j : J => ‖v j‖ ^ (2 : ℝ≥0∞).toReal) := (memℓp_gen_iff realTwo).mp v.property
  exact hU.mul_of_nonneg hV
    (fun _ => Real.rpow_nonneg (norm_nonneg _) _) (fun _ => Real.rpow_nonneg (norm_nonneg _) _)

private def tensorVector {I J : Type} (u : Hilbert I) (v : Hilbert J) : Hilbert (I × J) :=
  ⟨fun p => u p.1 * v p.2, (memℓp_gen_iff realTwo).mpr (tensorVector_summable u v)⟩

private theorem norm_tensorVector_le {I J : Type} (u : Hilbert I) (v : Hilbert J) :
    ‖tensorVector u v‖ ≤ ‖u‖ * ‖v‖ := by
  apply lp.norm_le_of_tsum_le realTwo (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  change ∑' p : I × J, ‖u p.1 * v p.2‖ ^ (2 : ℝ≥0∞).toReal ≤ (‖u‖ * ‖v‖) ^ (2 : ℝ≥0∞).toReal
  simp_rw [norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _), lp.norm_rpow_eq_tsum realTwo]
  have hU := (memℓp_gen_iff realTwo).mp u.property
  have hV := (memℓp_gen_iff realTwo).mp v.property
  apply le_of_eq
  symm
  apply tsum_mul_tsum_of_summable_norm
  · simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)] using hU
  · simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)] using hV

/-- The coefficientwise tensor product of two trace-class matrices is trace class. -/
theorem traceClass_tensor {I J : Type} {X : Matrix I I ℂ} {Y : Matrix J J ℂ}
    (hX : IsTraceClass X) (hY : IsTraceClass Y) :
    IsTraceClass (QAlgorithms.Papers.Independent.Dependency50.P33.productCoeff X Y) := by
  obtain ⟨R⟩ := hX
  obtain ⟨S⟩ := hY
  let appL (n : ℕ × ℕ) := tensorVector (R.left n.1) (S.left n.2)
  let appR (n : ℕ × ℕ) := tensorVector (R.right n.1) (S.right n.2)
  refine ⟨⟨appL ∘ Nat.pairEquiv.symm, appR ∘ Nat.pairEquiv.symm,?_,?_⟩⟩
  · let a (n : ℕ × ℕ) := ‖appL n‖ * ‖appR n‖
    change Summable (a ∘ Nat.pairEquiv.symm)
    apply Nat.pairEquiv.symm.summable_iff.mpr
    have h := R.summable.mul_of_nonneg S.summable (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
    refine Summable.of_nonneg_of_le (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)) (fun n => ?_) h
    change ‖appL n‖ * ‖appR n‖ ≤ (‖R.left n.1‖ * ‖R.right n.1‖) * (‖S.left n.2‖ * ‖S.right n.2‖)
    calc
      _ ≤ (‖R.left n.1‖ * ‖S.left n.2‖) * (‖R.right n.1‖ * ‖S.right n.2‖) :=
        mul_le_mul (norm_tensorVector_le _ _) (norm_tensorVector_le _ _)
          (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = _ := by ring
  · intro i j
    rw [← Nat.pairEquiv.tsum_eq]
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
    change X i.1 j.1 * Y i.2 j.2 = _
    rw [R.coefficients, S.coefficients, tsum_mul_tsum_of_summable_norm
      (coefficients_abs_summable R i.1 j.1) (coefficients_abs_summable S i.2 j.2)]
    apply tsum_congr
    intro n
    simp [appL, appR, tensorVector]
    ring

private theorem amplify_comp {I J K A : Type} (T : Matrix I I ℂ → Matrix J J ℂ)
    (V : Matrix J J ℂ → Matrix K K ℂ) (X : Matrix (I × A) (I × A) ℂ) :
    tensorApply (V ∘ T) X = tensorApply V (tensorApply T X) := rfl

/-- The trace-class channel predicate is stable under composition. -/
theorem traceClassChannel_comp {I J K : Type} {T : Matrix I I ℂ → Matrix J J ℂ}
    {V : Matrix J J ℂ → Matrix K K ℂ} (hT : IsTraceClassChannel T) (hV : IsTraceClassChannel V) :
    IsTraceClassChannel (V ∘ T) := by
  refine ⟨fun X hX => hV.1 _ (hT.1 X hX), ?_, ?_, ?_⟩
  · intro X Y hx hy
    simp only [Function.comp_apply,hT.2.1 X Y hx hy,hV.2.1 _ _ (hT.1 _ hx) (hT.1 _ hy)]
  · intro c X hX
    simp only [Function.comp_apply,hT.2.2.1 c X hX,hV.2.2.1 c _ (hT.1 _ hX)]
  · intro n ρ
    rw [amplify_comp]
    exact hV.2.2.2 n ⟨_,hT.2.2.2 n ρ⟩

end GaussRepeaterNoGo.BlockVerification

open Matrix
open scoped ComplexOrder
open QAlgorithms.Papers.Independent.Dependency50.P33 (IsTraceClass tensorApply)

namespace GaussRepeaterNoGo.BlockVerification

noncomputable def recoverChoiCorner {A B : Type} [Fintype A] (w : A → ℝ)
    (J : Matrix (A × B) (A × B) ℂ) (X : Matrix A A ℂ) : Matrix B B ℂ :=
  fun i j => ∑ u, ∑ v, ((w u : ℂ) * (w v : ℂ))⁻¹ * X u v * J (u,i) (v,j)

/-- Finite input corners of a trace-class Choi operator produce trace-class outputs, even on an infinite basis. -/
theorem recoverChoiCorner_traceClass {A B : Type} [Fintype A] (w : A → ℝ)
    (J : Matrix (A × B) (A × B) ℂ) (hJ : IsTraceClass J) (X : Matrix A A ℂ) :
    IsTraceClass (recoverChoiCorner w J X) := by
  have he : recoverChoiCorner w J X =
      ∑ u : A, ∑ v : A, (((w u : ℂ) * (w v : ℂ))⁻¹ * X u v) •
        J.submatrix (fun i : B => (u,i)) (fun j : B => (v,j)) := by
    ext i j
    simp [recoverChoiCorner, Matrix.sum_apply]
  rw [he]
  apply traceClass_sum
  intro u hu
  apply traceClass_sum
  intro v hv
  apply traceClass_scalar
  exact traceClass_corner hJ _ _ (fun i j eq => congrArg Prod.snd eq) (fun i j eq => congrArg Prod.snd eq)

private theorem recoverChoi_pos_aux {A B C D : Type} [Fintype A] [Fintype D] (w : A → ℝ)
    (J : Matrix (A × B) (A × B) ℂ) (hJ : J.PosSemidef)
    (X : Matrix (A × C) (A × C) ℂ) (hX : X.PosSemidef) (l : D → B) (r : D → C) :
    Matrix.PosSemidef ((tensorApply (recoverChoiCorner w J) X).submatrix (fun i => (l i,r i)) (fun i => (l i,r i))) := by
  classical
  let Y : Matrix (A × D) (A × D) ℂ := fun a b => J (a.1,l a.2) (b.1,l b.2) * X (a.1,r a.2) (b.1,r b.2)
  have hY : Y.PosSemidef := by
    exact ((hJ.submatrix (fun a : A × D => (a.1,l a.2))).hadamard
      (hX.submatrix (fun a : A × D => (a.1,r a.2))))
  let P : Matrix D (A × D) ℂ := fun i a => if a.2 = i then (w a.1 : ℂ)⁻¹ else 0
  have hP := hY.mul_mul_conjTranspose_same P
  have hPY (i : D) (a : A × D) :
      (P * Y) i a = ∑ u : A, (w u : ℂ)⁻¹ * Y (u,i) a := by
    rw [Matrix.mul_apply]
    simp [P, Fintype.sum_prod_type, ite_mul, Finset.sum_ite_eq']
  have hPt (a : A × D) (j : D) :
      Pᴴ a j = if a.2 = j then (w a.1 : ℂ)⁻¹ else 0 := by
    rw [Matrix.conjTranspose_apply]
    by_cases h : a.2 = j <;> simp [P, h]
  let F : Matrix D D ℂ := (tensorApply (recoverChoiCorner w J) X).submatrix (fun i => (l i,r i)) (fun i => (l i,r i))
  change F.PosSemidef
  suffices he : F = P * Y * Pᴴ by rw [he]; exact hP
  ext i j
  rw [Matrix.mul_apply]
  simp only [Fintype.sum_prod_type, hPY, hPt, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, Finset.sum_mul]
  dsimp [F, tensorApply, recoverChoiCorner]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u hu
  apply Finset.sum_congr rfl
  intro v hv
  simp only [Y, _root_.mul_inv_rev]
  ring

/-- Complete positivity of finite-input weighted Choi reconstruction on arbitrary output and ancilla bases. -/
theorem recoverChoiCorner_cp {A B C : Type} [Fintype A] (w : A → ℝ)
    (J : Matrix (A × B) (A × B) ℂ) (hJ : J.PosSemidef)
    (X : Matrix (A × C) (A × C) ℂ) (hX : X.PosSemidef) :
    (tensorApply (recoverChoiCorner w J) X).PosSemidef := by
  classical
  let T := tensorApply (recoverChoiCorner w J) X
  have hsub (s : Finset (B × C)) : (T.submatrix (Subtype.val : s → B × C) Subtype.val).PosSemidef :=
    recoverChoi_pos_aux w J hJ X hX (fun i : s => i.val.1) (fun i : s => i.val.2)
  change T.PosSemidef
  refine ⟨?_,?_⟩
  · ext i j
    let s : Finset (B × C) := {i,j}
    have hi : i ∈ s := by simp [s]
    have hj : j ∈ s := by simp [s]
    exact (hsub s).isHermitian.apply ⟨i,hi⟩ ⟨j,hj⟩
  · intro x
    have h := (hsub x.support).dotProduct_mulVec_nonneg (fun i : x.support => x i)
    simpa [Finsupp.sum, ← Finset.sum_attach x.support, ← Finset.subtype_mem_eq_attach,
      ← Finsupp.subtypeDomain_apply, ← Finsupp.support_subtypeDomain, Matrix.mulVec, dotProduct,
      Finset.mul_sum, mul_assoc] using h

end GaussRepeaterNoGo.BlockVerification


open QAlgorithms.Papers.Independent.Dependency50.P33 (IsDensity IsTraceClassChannel)

namespace GaussRepeaterNoGo.BlockVerification

private theorem diagonal_norm_summable {I : Type} {M : Matrix I I ℂ} (hM : IsTraceClass M) :
    Summable (fun i => ‖M i i‖) := by
  obtain ⟨R⟩ := hM
  let g : ℕ × I → ℝ := fun z => ‖R.left z.1 z.2‖ * ‖R.right z.1 z.2‖
  have h₂ : (2 : ℝ≥0∞).toReal.HolderConjugate (2 : ℝ≥0∞).toReal := by
    rw [Real.holderConjugate_iff]
    norm_num
  have hprod : Summable g := by
    apply (summable_prod_of_nonneg (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
    refine ⟨fun n => lp.summable_mul h₂ (R.left n) (R.right n),?_⟩
    exact Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (fun n => lp.tsum_mul_le_mul_norm' h₂ (R.left n) (R.right n)) R.summable
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => ?_) hprod.prod_symm.prod
  rw [R.coefficients]
  simpa only [g, Function.comp_apply, Prod.swap_prod_mk, norm_mul, norm_star] using
    (norm_tsum_le_tsum_norm (coefficients_abs_summable R i i))

theorem diagonal_summable {I : Type} {M : Matrix I I ℂ} (hM : IsTraceClass M) :
    Summable (fun i => M i i) := (diagonal_norm_summable hM).of_norm

/-- The exact weighted input marginal of a trace-class Choi corner implies trace preservation. -/
theorem recoverChoiCorner_preserves_trace {A B : Type} [Fintype A] [DecidableEq A]
    (w : A → ℝ) (hw : ∀ u, w u ≠ 0) (J : Matrix (A × B) (A × B) ℂ) (hJ : IsTraceClass J)
    (htr : ∀ u v, ∑' j : B, J (u,j) (v,j) = if u = v then (w u : ℂ) * (w u : ℂ) else 0)
    (X : Matrix A A ℂ) : ∑' j : B, recoverChoiCorner w J X j j = ∑ u, X u u := by
  classical
  let Y (u v : A) (j : B) := ((w u : ℂ) * (w v : ℂ))⁻¹ * X u v * J (u,j) (v,j)
  have hs (u v : A) : Summable (Y u v) := (diagonal_summable
    (traceClass_corner hJ (fun i : B => (u,i)) (fun j : B => (v,j))
      (fun i j eq => congrArg Prod.snd eq) (fun i j eq => congrArg Prod.snd eq))).mul_left _
  have ht (u v : A) : ∑' j, Y u v j = if u = v then X u v else 0 := by
    dsimp [Y]
    rw [tsum_mul_left, htr]
    by_cases h : u = v
    · subst v
      have hw' : (w u : ℂ) ≠ 0 := by exact_mod_cast hw u
      have hn := mul_ne_zero hw' hw'
      rw [if_pos rfl, if_pos rfl, mul_right_comm, inv_mul_cancel₀ hn, one_mul]
    · simp [h]
  change (∑' j, ∑ u : A, ∑ v : A, Y u v j) = ∑ u, X u u
  have hS (u : A) (s : Finset A) : Summable (fun j => ∑ v ∈ s, Y u v j) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert v s hv ih =>
      simp only [Finset.sum_insert hv]
      exact (hs u v).add ih
  rw [Summable.tsum_finsetSum (fun u _ => hS u Finset.univ)]
  apply Finset.sum_congr rfl
  intro u _
  rw [Summable.tsum_finsetSum (fun v _ => hs u v)]
  simp only [ht, Finset.sum_ite_eq, Finset.mem_univ, if_true]

end GaussRepeaterNoGo.BlockVerification


namespace GaussRepeaterNoGo.BlockVerification

private theorem complexQuad_posSemidef {I : Type} [Fintype I] (M : Matrix I I ℂ)
    (h : ∀ z, 0 ≤ star z ⬝ᵥ (M *ᵥ z)) : M.PosSemidef := by
  classical
  apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
  refine ⟨?_,h⟩
  apply Matrix.isSymmetric_toEuclideanLin_iff.mp
  apply (LinearMap.isSymmetric_iff_inner_map_self_real _).mpr
  intro v
  have H : (inner ℂ v (M.toEuclideanLin v)).im = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toEuclideanLin_apply]
    rw [dotProduct_comm]
    exact (RCLike.nonneg_iff.mp (h v.ofLp)).2
  have hc := Complex.conj_eq_iff_im.mpr H
  rw [← inner_conj_symm (M.toEuclideanLin v) v]
  simpa using hc.symm

private theorem finsetQuad_submatrix {I : Type} (M : Matrix I I ℂ) (s : Finset I)
    (v : s → ℂ) (z : I → ℂ) (hz : ∀ i : s, z i = v i) :
    star v ⬝ᵥ (M.submatrix (Subtype.val : s → I) Subtype.val *ᵥ v) =
      ∑ i ∈ s, ∑ j ∈ s, star (z i) * M i j * z j := by
  calc
    _ = ∑ i : s, ∑ j : s, star (z i) * M i j * z j := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.submatrix_apply, hz, Finset.mul_sum, mul_assoc]
    _ = ∑ i : s, ∑ j ∈ s, star (z i) * M i j * z j := by
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_coe_sort s (fun j => star (z i) * M i j * z j)
    _ = _ := Finset.sum_coe_sort s (fun i => ∑ j ∈ s, star (z i) * M i j * z j)

theorem finite_quad_posSemidef {I : Type} {M : Matrix I I ℂ}
    (hM : ∀ (s : Finset I) (z : I → ℂ),
      (∑ i ∈ s, ∑ j ∈ s, star (z i) * M i j * z j).im = 0 ∧
      0 ≤ (∑ i ∈ s, ∑ j ∈ s, star (z i) * M i j * z j).re) : M.PosSemidef := by
  classical
  have hsub (s : Finset I) : (M.submatrix (Subtype.val : s → I) Subtype.val).PosSemidef := by
    apply complexQuad_posSemidef
    intro v
    let z (i : I) := if h : i ∈ s then v ⟨i,h⟩ else 0
    rw [finsetQuad_submatrix M s v z (fun i => dif_pos i.property)]
    exact RCLike.nonneg_iff.mpr ⟨(hM s z).2,(hM s z).1⟩
  refine ⟨?_,?_⟩
  · ext i j
    let s : Finset I := {i,j}
    have hi : i ∈ s := by simp [s]
    have hj : j ∈ s := by simp [s]
    exact (hsub s).isHermitian.apply ⟨i,hi⟩ ⟨j,hj⟩
  · intro x
    have h := (hsub x.support).dotProduct_mulVec_nonneg (fun i : x.support => x i)
    simpa [Finsupp.sum, ← Finset.sum_attach x.support, ← Finset.subtype_mem_eq_attach,
      ← Finsupp.subtypeDomain_apply, ← Finsupp.support_subtypeDomain, Matrix.mulVec, dotProduct,
      Finset.mul_sum, mul_assoc] using h

theorem posSemidef_finite_quad {I : Type} {M : Matrix I I ℂ} (hM : M.PosSemidef)
    (s : Finset I) (z : I → ℂ) :
    (∑ i ∈ s, ∑ j ∈ s, star (z i) * M i j * z j).im = 0 ∧
    0 ≤ (∑ i ∈ s, ∑ j ∈ s, star (z i) * M i j * z j).re := by
  have h := (hM.submatrix (Subtype.val : s → I)).dotProduct_mulVec_nonneg (fun i : s => z i)
  rwa [finsetQuad_submatrix M s _ z (fun _ => rfl), RCLike.nonneg_iff, and_comm] at h

private theorem recoverChoiCorner_amplified_traceClass {A B C : Type} [Fintype A]
    (w : A → ℝ) (J : Matrix (A × B) (A × B) ℂ) (hJ : IsTraceClass J)
    (X : Matrix (A × C) (A × C) ℂ) (hX : IsTraceClass X) :
    IsTraceClass (tensorApply (recoverChoiCorner w J) X) := by
  classical
  have hform : tensorApply (recoverChoiCorner w J) X =
      ∑ u : A, ∑ v : A, ((w u : ℂ) * (w v : ℂ))⁻¹ •
        QAlgorithms.Papers.Independent.Dependency50.P33.productCoeff
          (J.submatrix (fun i : B => (u,i)) (fun j : B => (v,j)))
          (X.submatrix (fun i : C => (u,i)) (fun j : C => (v,j))) := by
    ext i j
    simp only [tensorApply, recoverChoiCorner, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      QAlgorithms.Papers.Independent.Dependency50.P33.productCoeff, Matrix.submatrix_apply]
    apply Finset.sum_congr rfl
    intro u _
    apply Finset.sum_congr rfl
    intro v _
    ring
  rw [hform]
  apply traceClass_sum
  intro u _
  apply traceClass_sum
  intro v _
  apply traceClass_scalar
  exact traceClass_tensor ((traceClass_corner hJ (fun i : B => (u,i)) (fun j : B => (v,j))
    (fun i j eq => congrArg Prod.snd eq) (fun i j eq => congrArg Prod.snd eq)))
      (traceClass_corner hX (fun i : C => (u,i)) (fun j : C => (v,j))
        (fun i j eq => congrArg Prod.snd eq) (fun i j eq => congrArg Prod.snd eq))

end GaussRepeaterNoGo.BlockVerification

namespace GaussRepeaterNoGo.BlockVerification

private theorem trace_diag_fin_ancilla {B C : Type} [Fintype C] {M : Matrix (B × C) (B × C) ℂ}
    (hM : IsTraceClass M) : (∑' p : B × C, M p p) = ∑ c : C, ∑' b : B, M (b,c) (b,c) := by
  let e := Equiv.prodComm C B
  rw [← e.tsum_eq (fun p => M p p)]
  have hT : Summable (fun p : C × B => M (p.2,p.1) (p.2,p.1)) :=
    e.summable_iff.mpr (diagonal_summable hM)
  change (∑' p : C × B, M (p.2,p.1) (p.2,p.1)) = _
  rw [hT.tsum_prod, tsum_fintype]

theorem recoverChoiCorner_channel {A B : Type} [Fintype A] [DecidableEq A]
    (w : A → ℝ) (hw : ∀ u, w u ≠ 0) (J : Matrix (A × B) (A × B) ℂ)
    (hJ : IsTraceClass J) (hJp : J.PosSemidef)
    (htr : ∀ u v, ∑' j : B, J (u,j) (v,j) = if u = v then (w u : ℂ) * (w u : ℂ) else 0) :
    IsTraceClassChannel (recoverChoiCorner w J) := by
  refine ⟨fun X _ => recoverChoiCorner_traceClass w J hJ X, ?_,?_,?_⟩
  · intro X Y hx hy
    ext a b
    simp [recoverChoiCorner, mul_add, add_mul, Finset.sum_add_distrib]
  · intro c X hx
    ext a b
    simp only [recoverChoiCorner, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u hu
    apply Finset.sum_congr rfl
    intro v hv
    ring
  · intro n ρ
    let X := ρ.coefficients
    let M := tensorApply (recoverChoiCorner w J) X
    have hX : IsDensity X := ρ.density
    have hM := recoverChoiCorner_amplified_traceClass w J hJ X hX.1
    have hMp : M.PosSemidef := recoverChoiCorner_cp w J hJp X (finite_quad_posSemidef hX.2.1)
    change IsDensity M
    refine ⟨hM, posSemidef_finite_quad hMp, Complex.reCLM.summable (diagonal_summable hM),?_⟩
    have hT : ∑' p, M p p = ∑' p, X p p := by
      rw [trace_diag_fin_ancilla hM, trace_diag_fin_ancilla hX.1]
      apply Finset.sum_congr rfl
      intro k hk
      exact (recoverChoiCorner_preserves_trace w hw J hJ htr (fun i j => X (i,k) (j,k))).trans
        (tsum_fintype _).symm
    change (∑' p, Complex.reCLM (M p p)) = 1
    rw [← Complex.reCLM.map_tsum (diagonal_summable hM), hT,
      Complex.reCLM.map_tsum (diagonal_summable hX.1)]
    exact hX.2.2.2

end GaussRepeaterNoGo.BlockVerification


namespace GaussRepeaterNoGo.BlockVerification

private theorem traceClassChannel_map_sum {I J K : Type} (s : Finset K) (X : K → Matrix I I ℂ)
    {T : Matrix I I ℂ → Matrix J J ℂ} (hT : IsTraceClassChannel T)
    (hX : ∀ k ∈ s, IsTraceClass (X k)) : T (∑ k ∈ s, X k) = ∑ k ∈ s, T (X k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    simpa only [zero_smul] using hT.2.2.1 (0 : ℂ) (0 : Matrix I I ℂ) traceClass_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      hT.2.1 _ _ (hX a (Finset.mem_insert_self _ _))
        (traceClass_sum s X (fun k hk => hX k (Finset.mem_insert_of_mem hk))),
      ih (fun k hk => hX k (Finset.mem_insert_of_mem hk))]

/-- A positive, nonzero diagonal weight does not lose any coefficients of a channel on a finite input basis. -/
theorem recoverChoiCorner_eq_channel {A B : Type} [Fintype A] [DecidableEq A]
    (w : A → ℝ) (hw : ∀ u, w u ≠ 0) (T : Matrix A A ℂ → Matrix B B ℂ)
    (hT : IsTraceClassChannel T) (X : Matrix A A ℂ) :
    recoverChoiCorner w
      (fun a b => (w a.1 : ℂ) * (w b.1 : ℂ) * T (Matrix.single a.1 b.1 1) a.2 b.2) X = T X := by
  classical
  let U (u v : A) := Matrix.single u v (1 : ℂ)
  have hX : X = ∑ u : A, ∑ v : A, X u v • U u v := by
    ext i j
    have hs (u : A) : (∑ v, if i = u ∧ j = v then X u v else 0) = if i = u then X u j else 0 := by
      by_cases h : i = u <;> simp [h, Finset.sum_ite_eq]
    simp [U, Matrix.sum_apply, Matrix.single_apply, hs, Finset.sum_ite_eq, Eq.comm]
  have hS (u v : A) : IsTraceClass (X u v • U u v) := traceClass_scalar _ (traceClass_single _ _ _)
  have hX' : T X = ∑ u : A, ∑ v : A, X u v • T (U u v) := by
    conv_lhs => rw [hX]
    rw [traceClassChannel_map_sum _ _ hT (fun u _ => traceClass_sum _ _ (fun v _ => hS u v))]
    apply Finset.sum_congr rfl
    intro u _
    rw [traceClassChannel_map_sum _ _ hT (fun v _ => hS u v)]
    apply Finset.sum_congr rfl
    intro v _
    exact hT.2.2.1 _ _ (traceClass_single _ _ _)
  rw [hX']
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, recoverChoiCorner]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  have hu : (w u : ℂ) ≠ 0 := by exact_mod_cast hw u
  have hv : (w v : ℂ) ≠ 0 := by exact_mod_cast hw v
  dsimp [U]
  have h := inv_mul_cancel₀ (mul_ne_zero hu hv)
  calc
    _ = (((w u : ℂ) * (w v : ℂ))⁻¹ * ((w u : ℂ) * (w v : ℂ))) *
        (X u v * T (Matrix.single u v 1) i j) := by ring
    _ = _ := by rw [h, one_mul]

end GaussRepeaterNoGo.BlockVerification

open MeasureTheory Matrix
open scoped ENNReal ComplexOrder
open QAlgorithms.Papers.Independent.Dependency50.P33 (IsTraceClass IsDensity tensorApply)

namespace GaussRepeaterNoGo.BlockVerification

noncomputable def realTrace {I : Type} (M : Matrix I I ℂ) : ℝ := ∑' i, (M i i).re

lemma sum_reDiag {I : Type} {M : Matrix I I ℂ} (h : IsTraceClass M) :
    Summable fun i => (M i i).re := Complex.reCLM.summable (diagonal_summable h)

lemma posOp_diag_nonneg {I : Type} {M : Matrix I I ℂ} (h : IsPosOp M) (i : I) : 0 ≤ (M i i).re :=
  (RCLike.nonneg_iff.mp (finite_quad_posSemidef h).diag_nonneg).1

lemma realTrace_nonneg {I : Type} {M : Matrix I I ℂ} (h : IsPosOp M) : 0 ≤ realTrace M :=
  tsum_nonneg (posOp_diag_nonneg h)

lemma entry_sq_le_diag {I : Type} {M : Matrix I I ℂ} (hP : IsPosOp M) (i j : I) :
    ‖M i j‖^2 ≤ (M i i).re * (M j j).re := by
  classical
  let e : Fin 2 → I := ![i,j]
  have hd := ((finite_quad_posSemidef hP).submatrix e).det_nonneg
  have hij : M j i = star (M i j) := ((finite_quad_posSemidef hP).isHermitian.apply j i).symm
  have hii : M i i = ((M i i).re : ℂ) := by
    apply Complex.ext
    · rfl
    · simpa using (hP {i} (fun _ => 1)).1
  have hjj : M j j = ((M j j).re : ℂ) := by
    apply Complex.ext
    · rfl
    · simpa using (hP {j} (fun _ => 1)).1
  rw [Matrix.det_fin_two] at hd
  change 0 ≤ M i i * M j j - M i j * M j i at hd
  rw [hij,hii,hjj,Complex.star_def,Complex.mul_conj, ← Complex.sq_norm,
    ← Complex.ofReal_mul, ← Complex.ofReal_sub] at hd
  exact sub_nonneg.mp (RCLike.ofReal_nonneg.mp hd)
lemma entry_norm_le_realTrace {I : Type} {M : Matrix I I ℂ} (hM : IsTraceClass M) (hP : IsPosOp M) (i j : I) :
    ‖M i j‖ ≤ realTrace M := by
  have hsq := entry_sq_le_diag hP i j
  have hbound (k : I) : (M k k).re ≤ realTrace M := (sum_reDiag hM).le_tsum k (fun _ _ => posOp_diag_nonneg hP _)
  have hle : ‖M i j‖^2 ≤ (realTrace M)^2 := hsq.trans
    (by simpa [pow_two] using mul_le_mul (hbound i) (hbound j) (posOp_diag_nonneg hP j) (realTrace_nonneg hP))
  exact (sq_le_sq₀ (norm_nonneg _) (realTrace_nonneg hP)).mp hle

lemma posOp_add {I : Type} {M N : Matrix I I ℂ} (hM : IsPosOp M) (hN : IsPosOp N) : IsPosOp (M+N) :=
  posSemidef_finite_quad ((finite_quad_posSemidef hM).add (finite_quad_posSemidef hN))

lemma realTrace_add {I : Type} {M N : Matrix I I ℂ} (hM : IsTraceClass M) (hN : IsTraceClass N) :
    realTrace (M+N) = realTrace M + realTrace N := by
  simp only [realTrace, Matrix.add_apply, Complex.add_re, (sum_reDiag hM).tsum_add (sum_reDiag hN)]

lemma realTrace_real_smul {I : Type} (r : ℝ) (M : Matrix I I ℂ) :
    realTrace ((r : ℂ) • M) = r * realTrace M := by
  simp only [realTrace, Matrix.smul_apply, smul_eq_mul, Complex.re_ofReal_mul, tsum_mul_left]

lemma realTrace_mono {I : Type} {M N : Matrix I I ℂ} (hM : IsTraceClass M) (hN : IsTraceClass N)
    (hMN : IsPosOp (N - M)) : realTrace M ≤ realTrace N := by
  apply (sum_reDiag hM).tsum_le_tsum _ (sum_reDiag hN)
  intro i
  have := posOp_diag_nonneg hMN i
  simpa [sub_nonneg] using this

lemma zero_of_positive_trace_zero {I : Type} {M : Matrix I I ℂ} (hM : IsTraceClass M)
    (hP : IsPosOp M) (h0 : realTrace M = 0) : M = 0 := by
  ext i j
  exact norm_le_zero_iff.mp (by simpa [h0] using entry_norm_le_realTrace hM hP i j)

private def unitAncilla (I : Type) : I × Fin 1 ≃ I where
  toFun := Prod.fst
  invFun := fun i => (i,0)
  left_inv := fun ⟨_i,j⟩ => Prod.ext rfl (Subsingleton.elim 0 j)
  right_inv := fun _ => rfl

lemma ae_instrument_positive {Ω I J : Type} [MeasureSpace Ω]
    {T : Ω → Matrix I I ℂ → Matrix J J ℂ} {M : Matrix I I ℂ} (hT : IsInstrument T)
    (hM : IsTraceClass M) (hP : IsPosOp M) : ∀ᵐ x, IsPosOp (T x M) := by
  let e := unitAncilla I
  let f := unitAncilla J
  let A := M.submatrix e e
  have hA := traceClass_corner hM e e e.injective e.injective
  have hAp : IsPosOp A := posSemidef_finite_quad ((finite_quad_posSemidef hP).submatrix e)
  filter_upwards [hT.completelyPositive 1 A hA hAp] with x hx
  exact posSemidef_finite_quad ((finite_quad_posSemidef hx).submatrix f.symm)

lemma posOp_real_smul {I : Type} (r : ℝ) (hr : 0 ≤ r) {M : Matrix I I ℂ} (hM : IsPosOp M) :
    IsPosOp ((r : ℂ) • M) := by
  intro s z
  have he : (∑ i ∈ s, ∑ j ∈ s, star (z i) * ((r : ℂ) • M) i j * z j) =
      (r : ℂ) * (∑ i ∈ s, ∑ j ∈ s, star (z i) * M i j * z j) := by
    simp only [Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
  rw [he,Complex.im_ofReal_mul,Complex.re_ofReal_mul,(hM s z).1,mul_zero]
  exact ⟨rfl, mul_nonneg hr (hM s z).2⟩

/-- A positive trace-class input has integrated output trace equal to its original trace. -/
theorem instrument_integrated_pos_trace {Ω I J : Type} [MeasureSpace Ω] [Countable J]
    {T : Ω → Matrix I I ℂ → Matrix J J ℂ} (hT : IsInstrument T)
    {M : Matrix I I ℂ} (hM : IsTraceClass M) (hP : IsPosOp M) :
    (∫⁻ x, ENNReal.ofReal (realTrace (T x M))) = ENNReal.ofReal (realTrace M) := by
  let p := realTrace M
  rcases (realTrace_nonneg hP).eq_or_lt with hp | hp
  · have hM0 := zero_of_positive_trace_zero hM hP hp.symm
    have he := hT.map_smul 0 (0 : Matrix I I ℂ) traceClass_zero
    rw [hM0]
    have hr : (fun x => ENNReal.ofReal (realTrace (T x 0))) =ᵐ[volume] 0 := by
      filter_upwards [he] with x hx
      have hxx : T x 0 = 0 := by simpa using hx
      simp [hxx,realTrace]
    rw [lintegral_congr_ae hr]
    simp [realTrace]
  · let X := ((p⁻¹ : ℝ) : ℂ) • M
    have hXtr := traceClass_scalar ((p⁻¹ : ℝ) : ℂ) hM
    have hXp : IsPosOp X := posOp_real_smul p⁻¹ (inv_nonneg.mpr hp.le) hP
    have hXd : IsDensity X := ⟨hXtr,hXp,sum_reDiag hXtr,by
      change realTrace X = 1
      rw [realTrace_real_smul, inv_mul_cancel₀ hp.ne']⟩
    have hMrep : (p : ℂ) • X = M := by
      dsimp [X]
      rw [smul_smul, mul_inv_cancel₀ hp.ne', one_smul]
    rw [← hMrep]
    have hmeas : Measurable (fun x => ENNReal.ofReal (realTrace (T x X))) := by
      apply Measurable.ennreal_ofReal
      exact Measurable.tsum (fun i => Complex.continuous_re.measurable.comp (hT.measurable X hXtr i i))
    have he : (fun x => ENNReal.ofReal (realTrace (T x ((p : ℂ) • X)))) =ᵐ[volume]
        fun x => ENNReal.ofReal p * ENNReal.ofReal (realTrace (T x X)) := by
      filter_upwards [hT.map_smul (p : ℂ) X hXtr] with x hx
      rw [hx, realTrace_real_smul, ENNReal.ofReal_mul hp.le]
    have hN : (∫⁻ x, ENNReal.ofReal (realTrace (T x X))) = 1 := hT.normalized X hXd
    rw [lintegral_congr_ae he, lintegral_const_mul _ hmeas, hN, mul_one, hMrep]

end GaussRepeaterNoGo.BlockVerification

open MeasureTheory Matrix Filter
open scoped ENNReal
open QAlgorithms.RealRegisters (Hilbert)
open QAlgorithms.Papers.Independent.Dependency50.P33 (IsTraceClass IsDensity NuclearExpansion)

namespace GaussRepeaterNoGo.BlockVerification

private theorem twoExponent_pos : 0 < (2 : ℝ≥0∞).toReal := by norm_num

private def diagonalVector {I : Type} (c : I → ℂ) {b : ℝ} (_hb : 0 ≤ b) (hc : ∀ i, ‖c i‖ ≤ b)
    (u : Hilbert I) : Hilbert I := by
  refine ⟨fun i => c i * u i, (memℓp_gen_iff twoExponent_pos).mpr ?_⟩
  have hs := (memℓp_gen_iff twoExponent_pos).mp u.property
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hs ⊢
  refine Summable.of_nonneg_of_le (fun i => sq_nonneg _) (fun i => ?_) (hs.mul_left (b^2))
  rw [norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hc i) 2) (sq_nonneg _)

private theorem diagonalVector_norm_le {I : Type} (c : I → ℂ) {b : ℝ} (hb : 0 ≤ b) (hc : ∀ i, ‖c i‖ ≤ b)
    (u : Hilbert I) : ‖diagonalVector c hb hc u‖ ≤ b * ‖u‖ := by
  apply lp.norm_le_of_tsum_le twoExponent_pos (mul_nonneg hb (norm_nonneg _))
  rw [Real.mul_rpow hb (norm_nonneg _), lp.norm_rpow_eq_tsum twoExponent_pos u]
  have hs := (memℓp_gen_iff twoExponent_pos).mp u.property
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hs ⊢
  rw [← tsum_mul_left]
  have hleft := (memℓp_gen_iff twoExponent_pos).mp (diagonalVector c hb hc u).property
  simp only [ENNReal.toReal_ofNat,Real.rpow_two] at hleft
  apply hleft.tsum_le_tsum _ (hs.mul_left (b^2))
  intro i
  change ‖c i * u i‖ ^ 2 ≤ _
  rw [norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hc i) 2) (sq_nonneg _)

private def diagonalCongr {I : Type} (c : I → ℂ) (X : Matrix I I ℂ) : Matrix I I ℂ :=
  fun i j => c i * X i j * star (c j)

private theorem diagonalCongr_traceClass {I : Type} (c : I → ℂ) {b : ℝ} (hb : 0 ≤ b) (hc : ∀ i, ‖c i‖ ≤ b)
    {X : Matrix I I ℂ} (hX : IsTraceClass X) : IsTraceClass (diagonalCongr c X) := by
  obtain ⟨R⟩ := hX
  let E := diagonalVector c hb hc
  refine ⟨⟨fun n => E (R.left n), fun n => E (R.right n), ?_, ?_⟩⟩
  · refine Summable.of_nonneg_of_le (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)) (fun n => ?_) (R.summable.mul_left (b^2))
    have hm := mul_le_mul (diagonalVector_norm_le c hb hc (R.left n)) (diagonalVector_norm_le c hb hc (R.right n))
      (norm_nonneg _) (mul_nonneg hb (norm_nonneg _))
    exact hm.trans_eq (by ring)
  · intro i j
    simp only [diagonalCongr,R.coefficients,← tsum_mul_left,← tsum_mul_right]
    apply tsum_congr
    intro n
    change c i * (R.left n i * star (R.right n j)) * star (c j) =
      (c i * R.left n i) * star (c j * R.right n j)
    rw [star_mul]
    ring

private theorem diagonalCongr_positive {I : Type} (c : I → ℂ) {X : Matrix I I ℂ} (hX : IsPosOp X) :
    IsPosOp (diagonalCongr c X) := by
  intro s z
  let u (i : I) := star (c i) * z i
  have h : (∑ i ∈ s, ∑ j ∈ s, star (z i) * diagonalCongr c X i j * z j) =
      ∑ i ∈ s, ∑ j ∈ s, star (u i) * X i j * u j := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [u,diagonalCongr,star_mul,star_star]
    ring
  rw [h]
  exact hX s u

/-- The finite corner of a kernel, embedded into the same coefficient space. -/
def finiteFockCorner {I : Type} [DecidableEq I] (s : Finset I) (X : Matrix I I ℂ) : Matrix I I ℂ :=
  diagonalCongr (fun i => if i ∈ s then 1 else 0) X

private def outsideCorner {I : Type} [DecidableEq I] (s : Finset I) (X : Matrix I I ℂ) : Matrix I I ℂ :=
  diagonalCongr (fun i => if i ∈ s then 0 else 1) X

lemma finiteFockCorner_apply {I : Type} [DecidableEq I] (s : Finset I) (X : Matrix I I ℂ) (i j : I) :
    finiteFockCorner s X i j = if i ∈ s ∧ j ∈ s then X i j else 0 := by
  by_cases hi : i ∈ s <;> by_cases hj : j ∈ s <;> simp [finiteFockCorner,diagonalCongr,hi,hj]

private theorem outsideCorner_apply {I : Type} [DecidableEq I] (s : Finset I) (X : Matrix I I ℂ) (i j : I) :
    outsideCorner s X i j = if i ∉ s ∧ j ∉ s then X i j else 0 := by
  by_cases hi : i ∈ s <;> by_cases hj : j ∈ s <;> simp [outsideCorner,diagonalCongr,hi,hj]

lemma traceClass_finiteFockCorner {I : Type} [DecidableEq I] (s : Finset I) {X : Matrix I I ℂ} (hX : IsTraceClass X) :
    IsTraceClass (finiteFockCorner s X) :=
  diagonalCongr_traceClass _ zero_le_one (fun i => by by_cases hi : i ∈ s <;> simp [hi]) hX

private theorem traceClass_outsideCorner {I : Type} [DecidableEq I] (s : Finset I) {X : Matrix I I ℂ} (hX : IsTraceClass X) :
    IsTraceClass (outsideCorner s X) :=
  diagonalCongr_traceClass _ zero_le_one (fun i => by by_cases hi : i ∈ s <;> simp [hi]) hX

lemma positive_finiteFockCorner {I : Type} [DecidableEq I] (s : Finset I) {X : Matrix I I ℂ} (hX : IsPosOp X) :
    IsPosOp (finiteFockCorner s X) := diagonalCongr_positive _ hX

private theorem positive_outsideCorner {I : Type} [DecidableEq I] (s : Finset I) {X : Matrix I I ℂ} (hX : IsPosOp X) :
    IsPosOp (outsideCorner s X) := diagonalCongr_positive _ hX

lemma realTrace_finiteFockCorner {I : Type} [DecidableEq I] (s : Finset I) (X : Matrix I I ℂ) :
    realTrace (finiteFockCorner s X) = ∑ i ∈ s, (X i i).re := by
  unfold realTrace
  simp only [finiteFockCorner_apply, and_self, apply_ite, Complex.zero_re]
  simpa only [Set.indicator, Finset.mem_coe] using (sum_eq_tsum_indicator (fun i => (X i i).re) s).symm

private theorem realTrace_outsideCorner {I : Type} [DecidableEq I] (s : Finset I) {X : Matrix I I ℂ}
    (hX : IsTraceClass X) : realTrace (outsideCorner s X) = realTrace X - realTrace (finiteFockCorner s X) := by
  apply eq_sub_of_add_eq
  rw [← realTrace_add (traceClass_outsideCorner s hX) (traceClass_finiteFockCorner s hX)]
  unfold realTrace
  apply tsum_congr
  intro i
  by_cases hi : i ∈ s <;> simp [finiteFockCorner_apply,outsideCorner_apply,hi]

/-- Approximate a density by a finite corner with an order decomposition whose two positive
trace-class terms have arbitrarily small total trace. -/
theorem density_finite_corner_positive_error {I : Type} [DecidableEq I]
    {X : Matrix I I ℂ} (hX : IsDensity X) (ε : ℝ) (hε : 0 < ε) :
    ∃ (s : Finset I) (D E : Matrix I I ℂ),
      IsTraceClass D ∧ IsTraceClass E ∧ IsPosOp D ∧ IsPosOp E ∧
      X = finiteFockCorner s X + (D - E) ∧ realTrace D + realTrace E < ε := by
  let scale : ℝ := ε/4
  have hl : 0 < scale := by dsimp [scale]; positivity
  let e := ε / (2 * (3 + 2 * scale⁻¹))
  have he : 0 < e := by dsimp [e]; positivity
  have hta : realTrace X = 1 := hX.2.2.2
  have htₛ : HasSum (fun i => (X i i).re) 1 := hta ▸ (sum_reDiag hX.1).hasSum
  have hlarge := (tendsto_order.1 htₛ).1 (1-e) (by linarith)
  obtain ⟨s,hs⟩ := hlarge.exists
  let A := finiteFockCorner s X
  let B := outsideCorner s X
  have htA₁ : realTrace A ≤ 1 := by
    rw [realTrace_finiteFockCorner]
    rw [← hta]
    exact (sum_reDiag hX.1).sum_le_tsum s (fun i _ => posOp_diag_nonneg hX.2.1 i)
  have htB : realTrace B < e := by
    unfold B
    rw [realTrace_outsideCorner s hX.1, realTrace_finiteFockCorner, hta]
    linarith
  let C := diagonalCongr (fun i => if i ∈ s then (Real.sqrt scale : ℂ) else ((Real.sqrt scale)⁻¹ : ℝ)) X
  let E := (scale : ℂ) • A + ((1 + scale⁻¹ : ℝ) : ℂ) • B
  let D := C + (2 : ℂ) • B
  have hsr : 0 < Real.sqrt scale := Real.sqrt_pos.2 hl
  have hscp : (Real.sqrt scale)^2 = scale := Real.sq_sqrt hl.le
  have hinv : (Real.sqrt scale)⁻¹ ^ 2 = scale⁻¹ := by rw [inv_pow,hscp]
  have hC : IsTraceClass C := diagonalCongr_traceClass _ (b := max (Real.sqrt scale) (Real.sqrt scale)⁻¹)
    (le_trans hsr.le (le_max_left _ _)) (fun i => by
      by_cases hi : i ∈ s
      · rw [if_pos hi, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hsr.le]
        exact le_max_left _ _
      · rw [if_neg hi, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hsr.le)]
        exact le_max_right _ _) hX.1
  have hA := traceClass_finiteFockCorner s hX.1
  have hB := traceClass_outsideCorner s hX.1
  have hpA := positive_finiteFockCorner s hX.2.1
  have hpB := positive_outsideCorner s hX.2.1
  have hD : IsTraceClass D := traceClass_add hC (traceClass_scalar _ hB)
  have hE : IsTraceClass E := traceClass_add (traceClass_scalar _ hA) (traceClass_scalar _ hB)
  refine ⟨s,D,E,hD,hE, posOp_add (diagonalCongr_positive _ hX.2.1)
    (posOp_real_smul 2 zero_le_two hpB), posOp_add (posOp_real_smul scale hl.le hpA)
    (posOp_real_smul _ (by positivity) hpB),?_,?_⟩
  · ext i j
    by_cases hi : i ∈ s <;> by_cases hj : j ∈ s <;>
      simp only [A,B,C,D,E,finiteFockCorner_apply,outsideCorner_apply,diagonalCongr,hi,hj,
        not_true_eq_false,not_false_eq_true,and_true,and_false,false_and,if_true,if_false,
        Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Complex.star_def,Complex.conj_ofReal,
        zero_mul,mul_zero,add_zero,zero_add,sub_zero]
    · have hzc : (Real.sqrt scale : ℂ)^2 = (scale : ℂ) := by exact_mod_cast hscp
      linear_combination -X i j * hzc
    · have hzc : (Real.sqrt scale : ℂ) * ((Real.sqrt scale)⁻¹ : ℝ) = 1 := by exact_mod_cast mul_inv_cancel₀ hsr.ne'
      linear_combination -X i j * hzc
    · have hzc : ((Real.sqrt scale)⁻¹ : ℝ) * (Real.sqrt scale : ℂ) = 1 := by exact_mod_cast inv_mul_cancel₀ hsr.ne'
      linear_combination -X i j * hzc
    · have hzc : (((Real.sqrt scale)⁻¹ : ℝ) : ℂ)^2 = ((scale⁻¹ : ℝ) : ℂ) := by exact_mod_cast hinv
      push_cast at hzc ⊢
      linear_combination -X i j * hzc
  · have htC : realTrace C = scale * realTrace A + scale⁻¹ * realTrace B := by
      rw [← realTrace_real_smul scale, ← realTrace_real_smul scale⁻¹,
        ← realTrace_add (traceClass_scalar _ hA) (traceClass_scalar _ hB)]
      unfold realTrace
      apply tsum_congr
      intro i
      by_cases hi : i ∈ s
      · have hzc : (Real.sqrt scale : ℂ)^2 = (scale : ℂ) := by exact_mod_cast hscp
        have eq : C i i = (((scale : ℂ) • A + ((scale⁻¹ : ℝ) : ℂ) • B)) i i := by
          simp [C,diagonalCongr,A,B,finiteFockCorner_apply,outsideCorner_apply,hi,Complex.star_def]
          linear_combination X i i * hzc
        rw [eq]
      · have hzc : (((Real.sqrt scale)⁻¹ : ℝ) : ℂ)^2 = ((scale⁻¹ : ℝ) : ℂ) := by exact_mod_cast hinv
        have eq : C i i = (((scale : ℂ) • A + ((scale⁻¹ : ℝ) : ℂ) • B)) i i := by
          simp [C,diagonalCongr,A,B,finiteFockCorner_apply,outsideCorner_apply,hi,Complex.star_def]
          push_cast at hzc ⊢
          linear_combination X i i * hzc
        rw [eq]
    have hEa : realTrace E = scale * realTrace A + (1+scale⁻¹) * realTrace B := by
      change realTrace ((scale : ℂ) • A + ((1+scale⁻¹ : ℝ) : ℂ) • B) = _
      rw [realTrace_add (traceClass_scalar (scale : ℂ) (show IsTraceClass A from hA))
        (traceClass_scalar (((1+scale⁻¹ : ℝ) : ℂ)) (show IsTraceClass B from hB)), realTrace_real_smul, realTrace_real_smul]
    have hDa : realTrace D = realTrace C + 2 * realTrace B := by
      change realTrace (C + (2 : ℂ) • B) = _
      rw [realTrace_add hC (traceClass_scalar (2 : ℂ) (show IsTraceClass B from hB)),
        show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, realTrace_real_smul]
    rw [hEa,hDa,htC]
    have hbnd := mul_lt_mul_of_pos_left htB (show 0 < 3 + 2*scale⁻¹ by positivity)
    have hf : (3+2*scale⁻¹) * e = ε/2 := by unfold e; field_simp
    have hAA := mul_le_mul_of_nonneg_left htA₁ hl.le
    rw [hf] at hbnd
    dsimp [scale] at hbnd hAA ⊢
    linarith only [hbnd,hAA]

end GaussRepeaterNoGo.BlockVerification

open MeasureTheory Filter Matrix
open scoped ENNReal
open QAlgorithms.Papers.Independent.Dependency50.P33 (IsTraceClass IsDensity)

namespace GaussRepeaterNoGo.BlockVerification

private theorem ae_instrument_zero {Ω I J : Type} [MeasureSpace Ω] {T : Ω → Matrix I I ℂ → Matrix J J ℂ}
    (hT : IsInstrument T) : ∀ᵐ x, T x 0 = 0 := by
  filter_upwards [hT.map_smul 0 (0 : Matrix I I ℂ) traceClass_zero] with x hx
  simpa using hx

private theorem ae_instrument_sum {Ω I J L : Type} [MeasureSpace Ω]
    {T : Ω → Matrix I I ℂ → Matrix J J ℂ} (hT : IsInstrument T)
    (s : Finset L) (A : L → Matrix I I ℂ) (hA : ∀ i ∈ s, IsTraceClass (A i)) :
    ∀ᵐ x, T x (∑ i ∈ s, A i) = ∑ i ∈ s, T x (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ae_instrument_zero hT
  | @insert i s hi ih =>
    have hs (j : L) (hj : j ∈ s) := hA j (Finset.mem_insert_of_mem hj)
    have hAdd := hT.map_add (A i) (∑ j ∈ s, A j) (hA i (Finset.mem_insert_self i s)) (traceClass_sum s A hs)
    filter_upwards [hAdd,ih hs] with x ha hxs
    simp only [Finset.sum_insert hi,ha,hxs]

private theorem ae_instrument_sub {Ω I J : Type} [MeasureSpace Ω]
    {T : Ω → Matrix I I ℂ → Matrix J J ℂ} (hT : IsInstrument T)
    {A B : Matrix I I ℂ} (hA : IsTraceClass A) (hB : IsTraceClass B) :
    ∀ᵐ x, T x (A - B) = T x A - T x B := by
  have hn : IsTraceClass (-B) := by simpa using traceClass_scalar (-1) hB
  filter_upwards [hT.map_add A (-B) hA hn,hT.map_smul (-1) B hB] with x ha hs
  simpa [sub_eq_add_neg, show T x (-B) = -T x B by simpa using hs] using ha

private theorem trace_measurable {Ω I J : Type} [MeasureSpace Ω] [Countable J]
    {T : Ω → Matrix I I ℂ → Matrix J J ℂ} (hT : IsInstrument T) {X : Matrix I I ℂ} (hX : IsTraceClass X) :
    Measurable (fun x => ENNReal.ofReal (realTrace (T x X))) := by
  apply Measurable.ennreal_ofReal
  exact Measurable.tsum (fun i => Complex.continuous_re.measurable.comp (hT.measurable X hX i i))

private theorem cutoff_expansion {I : Type} [DecidableEq I] (s : Finset I) (X : Matrix I I ℂ) :
    finiteFockCorner s X = ∑ i ∈ s, ∑ j ∈ s, (X i j) • Matrix.single i j (1 : ℂ) := by
  ext i j
  simp only [finiteFockCorner_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.single_apply,
    mul_ite,mul_one,mul_zero]
  have h (a : I) : (∑ b ∈ s, if a = i ∧ b = j then X a b else 0) =
      if a = i then (if j ∈ s then X a j else 0) else 0 := by
    by_cases ha : a = i <;> simp [ha,Finset.sum_ite_eq']
  simp_rw [h]
  by_cases hi : i ∈ s <;> by_cases hj : j ∈ s <;> simp [hi,hj,Finset.sum_ite_eq']

private theorem instruments_agree_cutoff {Ω I J : Type} [MeasureSpace Ω] [DecidableEq I]
    {T U : Ω → Matrix I I ℂ → Matrix J J ℂ} (hT : IsInstrument T) (hU : IsInstrument U)
    (hUnits : ∀ i j, ∀ᵐ x, T x (Matrix.single i j 1) = U x (Matrix.single i j 1))
    (s : Finset I) (X : Matrix I I ℂ) : ∀ᵐ x, T x (finiteFockCorner s X) = U x (finiteFockCorner s X) := by
  rw [cutoff_expansion]
  let E (i j : I) := Matrix.single i j (1 : ℂ)
  have hE (i j : I) : IsTraceClass (E i j) := traceClass_single i j 1
  have hf (i j : I) : IsTraceClass (X i j • E i j) := traceClass_scalar _ (hE i j)
  have hin (i : I) : IsTraceClass (∑ j ∈ s, X i j • E i j) := traceClass_sum s _ (fun j _ => hf i j)
  have hh (i : I) : ∀ᵐ x, T x (∑ j ∈ s, X i j • E i j) = U x (∑ j ∈ s, X i j • E i j) := by
    have hj (j : I) : ∀ᵐ x, T x (X i j • E i j) = U x (X i j • E i j) := by
      filter_upwards [hT.map_smul (X i j) (E i j) (hE i j),hU.map_smul (X i j) (E i j) (hE i j),hUnits i j] with x h₁ h₂ h₃
      rw [h₁,h₂,h₃]
    have hs : ∀ᵐ x, ∀ j ∈ s, T x (X i j • E i j) = U x (X i j • E i j) := s.eventually_all.mpr fun j _ => hj j
    filter_upwards [ae_instrument_sum hT s _ (fun j _ => hf i j),ae_instrument_sum hU s _ (fun j _ => hf i j),hs] with x h₁ h₂ h₃
    rw [h₁,h₂]
    exact Finset.sum_congr rfl h₃
  have hss : ∀ᵐ x, ∀ i ∈ s, T x (∑ j ∈ s, X i j • E i j) = U x (∑ j ∈ s, X i j • E i j) := s.eventually_all.mpr fun i _ => hh i
  filter_upwards [ae_instrument_sum hT s _ (fun i _ => hin i),ae_instrument_sum hU s _ (fun i _ => hin i),hss] with x h₁ h₂ h₃
  rw [h₁,h₂]
  exact Finset.sum_congr rfl h₃

private theorem integrated_error_of_order_decomposition {Ω I J : Type} [MeasureSpace Ω] [Countable J]
    {T : Ω → Matrix I I ℂ → Matrix J J ℂ} (hT : IsInstrument T)
    {X A D E : Matrix I I ℂ} (hA : IsTraceClass A) (hD : IsTraceClass D) (hE : IsTraceClass E)
    (hpD : IsPosOp D) (hpE : IsPosOp E) (he : X = A + (D-E)) (i j : J) :
    (∫⁻ x, ENNReal.ofReal ‖T x X i j - T x A i j‖) ≤ ENNReal.ofReal (realTrace D + realTrace E) := by
  have hDE : IsTraceClass (D-E) := by
    rw [sub_eq_add_neg]
    exact traceClass_add hD (by simpa using traceClass_scalar (-1) hE)
  have hle : ∀ᵐ x, ENNReal.ofReal ‖T x X i j - T x A i j‖ ≤
      ENNReal.ofReal (realTrace (T x D)) + ENNReal.ofReal (realTrace (T x E)) := by
    filter_upwards [hT.map_add A (D-E) hA hDE,ae_instrument_sub hT hD hE,
      hT.traceClass D hD,hT.traceClass E hE,ae_instrument_positive hT hD hpD,ae_instrument_positive hT hE hpE] with x ha hs htD htE hposD hposE
    have hdiff : T x X i j - T x A i j = T x D i j - T x E i j := by
      rw [he,ha,hs,Matrix.add_apply,Matrix.sub_apply]
      ring
    rw [hdiff, ← ENNReal.ofReal_add (realTrace_nonneg hposD) (realTrace_nonneg hposE)]
    exact ENNReal.ofReal_le_ofReal ((norm_sub_le _ _).trans (add_le_add
      (entry_norm_le_realTrace htD hposD i j) (entry_norm_le_realTrace htE hposE i j)))
  refine (lintegral_mono_ae hle).trans ?_
  rw [lintegral_add_left (trace_measurable hT hD),instrument_integrated_pos_trace hT hD hpD,
    instrument_integrated_pos_trace hT hE hpE, ENNReal.ofReal_add (realTrace_nonneg hpD) (realTrace_nonneg hpE)]

/-- On arbitrary density operators, an instrument is determined up to null sets by the
countable family of matrix units. This includes infinite-support entangled inputs. -/
theorem instrument_ae_eq_on_density_of_matrix_units {Ω I J : Type} [MeasureSpace Ω] [Countable J]
    [DecidableEq I] {T U : Ω → Matrix I I ℂ → Matrix J J ℂ} (hT : IsInstrument T) (hU : IsInstrument U)
    (hUnits : ∀ i j, ∀ᵐ x, T x (Matrix.single i j 1) = U x (Matrix.single i j 1))
    {X : Matrix I I ℂ} (hX : IsDensity X) : ∀ᵐ x, T x X = U x X := by
  have he (i j : J) : ∀ᵐ x, T x X i j = U x X i j := by
    let F (x : Ω) := ENNReal.ofReal ‖T x X i j - U x X i j‖
    have hm : Measurable F := ((hT.measurable X hX.1 i j).sub (hU.measurable X hX.1 i j)).norm.ennreal_ofReal
    have hz : (∫⁻ x, F x) = 0 := by
      apply le_antisymm ?_ bot_le
      apply ENNReal.le_of_forall_pos_le_add
      intro ε hε _
      have hε' : 0 < (ε : ℝ) / 2 := by exact div_pos (NNReal.coe_pos.mpr hε) zero_lt_two
      obtain ⟨s,D,E,hD,hE,hpD,hpE,hEq,he⟩ := density_finite_corner_positive_error hX _ hε'
      let A := finiteFockCorner s X
      let G (T : Ω → Matrix I I ℂ → Matrix J J ℂ) (x : Ω) :=
        ENNReal.ofReal ‖T x X i j - T x A i j‖
      have hA := traceClass_finiteFockCorner s hX.1
      have hc := instruments_agree_cutoff hT hU hUnits s X
      have hGT : Measurable (G T) := ((hT.measurable X hX.1 i j).sub (hT.measurable A hA i j)).norm.ennreal_ofReal
      have hle : ∀ᵐ x, F x ≤ G T x + G U x := by
        filter_upwards [hc] with x hx
        have hentry : T x A i j = U x A i j := congrFun (congrFun hx i) j
        have hdiff : T x X i j - U x X i j = (T x X i j - T x A i j) - (U x X i j - U x A i j) := by
          rw [hentry]; ring
        dsimp [F,G]
        rw [hdiff, ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (norm_sub_le _ _)
      refine (lintegral_mono_ae hle).trans ?_
      rw [lintegral_add_left hGT]
      have huT := integrated_error_of_order_decomposition hT hA hD hE hpD hpE hEq i j
      have huU := integrated_error_of_order_decomposition hU hA hD hE hpD hpE hEq i j
      have hab : 0 ≤ realTrace D + realTrace E := add_nonneg (realTrace_nonneg hpD) (realTrace_nonneg hpE)
      refine (add_le_add huT huU).trans ?_
      change _ ≤ (0 : ℝ≥0∞) + ε
      rw [← ENNReal.ofReal_add hab hab,zero_add, ← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    filter_upwards [(lintegral_eq_zero_iff hm).mp hz] with x hx
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (ENNReal.ofReal_eq_zero.mp hx))
  have hall : ∀ᵐ x, ∀ i j : J, T x X i j = U x X i j := ae_all_iff.mpr (fun i => ae_all_iff.mpr (he i))
  filter_upwards [hall] with x hx
  exact Matrix.ext hx

end GaussRepeaterNoGo.BlockVerification

open MeasureTheory Matrix
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Dependency50.P33 (IsDensity)
open QAlgorithms.Papers.Independent.Support50.P14 (OscillatorKernel)

namespace GaussRepeaterNoGo.BlockVerification

private theorem tensorOps_single {n N : ℕ} (u v : Occupation (Fin n × Fin N)) :
    tensorOps (fun i => Matrix.single (fun j => u (i,j)) (fun j => v (i,j)) 1) = Matrix.single u v 1 := by
  classical
  ext a b
  by_cases ha : a = u <;> by_cases hb : b = v
  · subst a; subst b
    simp [tensorOps]
  · subst a
    obtain ⟨i,j,hj⟩ : ∃ i j, b (i,j) ≠ v (i,j) := by
      by_contra! h
      exact hb (funext fun x => h x.1 x.2)
    have hfun : (fun j => b (i,j)) ≠ (fun j => v (i,j)) := fun h => hj (congrFun h j)
    have hp : tensorOps (fun i => Matrix.single (fun j => u (i,j)) (fun j => v (i,j)) 1) u b = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [Matrix.single_apply,Ne.symm hfun]
    simp [Matrix.single_apply,Ne.symm hb,hp]
  all_goals
    obtain ⟨i,j,hj⟩ : ∃ i j, a (i,j) ≠ u (i,j) := by
      by_contra! h
      exact ha (funext fun x => h x.1 x.2)
    have hfun : (fun j => a (i,j)) ≠ (fun j => u (i,j)) := fun h => hj (congrFun h j)
    have hp : tensorOps (fun i => Matrix.single (fun j => u (i,j)) (fun j => v (i,j)) 1) a b = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [Matrix.single_apply,Ne.symm hfun]
    simp [Matrix.single_apply,Ne.symm ha,hp]

/-- Agreement on products of trace-class inputs determines the tensor power of a continuous
record instrument on all density operators, including entangled inputs across the copies. -/
theorem tensor_power_instrument_ae_unique {N K n : ℕ}
    {R : (Fin K → ℝ) → OscillatorKernel (Fin N) → OscillatorKernel (Fin N)}
    {P Q : (Fin n → Fin K → ℝ) → OscillatorKernel (Fin n × Fin N) → OscillatorKernel (Fin n × Fin N)}
    (hP : IsTensorPowerInstr R n P) (hQ : IsTensorPowerInstr R n Q)
    {X : OscillatorKernel (Fin n × Fin N)} (hX : IsDensity X) : ∀ᵐ x, P x X = Q x X := by
  classical
  refine instrument_ae_eq_on_density_of_matrix_units hP.1 hQ.1 (fun u v => ?_) hX
  let Y (i : Fin n) : OscillatorKernel (Fin N) := Matrix.single (fun j => u (i,j)) (fun j => v (i,j)) 1
  have hY (i : Fin n) := traceClass_single (fun j => u (i,j)) (fun j => v (i,j)) (1 : ℂ)
  rw [← tensorOps_single u v]
  filter_upwards [hP.2 Y hY, hQ.2 Y hY] with x hxP hxQ
  exact hxP.trans hxQ.symm

end GaussRepeaterNoGo.BlockVerification

namespace GaussRepeaterNoGo.BlockVerification

theorem _root_.solution {N K n : ℕ}
    {R : (Fin K → ℝ) → OscillatorKernel (Fin N) → OscillatorKernel (Fin N)}
    {P Q : (Fin n → Fin K → ℝ) → OscillatorKernel (Fin n × Fin N) → OscillatorKernel (Fin n × Fin N)}
    (hP : IsTensorPowerInstr R n P) (hQ : IsTensorPowerInstr R n Q)
    {X : OscillatorKernel (Fin n × Fin N)} (hX : IsDensity X) : ∀ᵐ x, P x X = Q x X := by
  exact tensor_power_instrument_ae_unique hP hQ hX

end GaussRepeaterNoGo.BlockVerification
