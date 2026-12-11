-- Prove2me | solution 1 for QObliqueEig.lemma_8
-- status  : ACCEPTED   (prove)
-- author  : @Max Petersen
-- created : 2026-12-11T00:43:06.091753+00:00
-- url     : https://prove2.me/submissions/41f0f62f-4900-4818-86ce-bb873980cbe7

import Mathlib
import Definitions.hex_78.hex_9d.Def_QObliqueEig_Core

set_option autoImplicit false

open scoped Matrix InnerProductSpace

namespace QObliqueEig158

variable {N : ℕ}

noncomputable def op (P : Matrix (Fin N) (Fin N) ℂ) :
    EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N) :=
  LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin P)

theorem specNorm_eq_op (P : Matrix (Fin N) (Fin N) ℂ) :
    QObliqueEig.specNorm P = ‖op P‖ := rfl

theorem op_mul (P Q : Matrix (Fin N) (Fin N) ℂ) :
    op (P * Q) = (op P).comp (op Q) := by
  ext x
  simp [op, Matrix.mulVec_mulVec]

theorem op_one : op (1 : Matrix (Fin N) (Fin N) ℂ) = ContinuousLinearMap.id ℂ _ := by
  ext x
  simp [op]

theorem op_sub (P Q : Matrix (Fin N) (Fin N) ℂ) : op (P - Q) = op P - op Q := by
  ext x
  simp [op]

/-- Key abstract step. `T` idempotent, `W = range T`, `S = 1 - T` (as CLM id minus).
Define `Bz = proj_W (T z)` for `z ∈ Wᗮ`; all equalities below are proved pointwise. -/
theorem norm_idempotent_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [Nontrivial E]
    (T : E →L[ℂ] E) (hT : ∀ x, T (T x) = T x)
    (hW : (LinearMap.range (T : E →ₗ[ℂ] E)) ≠ ⊥)
    (hWp : (LinearMap.range (T : E →ₗ[ℂ] E))ᗮ ≠ ⊥) :
    ‖T‖ = ‖ContinuousLinearMap.id ℂ E - T‖ := by
  classical
  set W : Submodule ℂ E := LinearMap.range (T : E →ₗ[ℂ] E) with hWdef
  -- abbreviations
  set projW : E →L[ℂ] E := W.starProjection with hprojW
  -- facts
  have hmemW : ∀ x : E, T x ∈ W := fun x => ⟨x, rfl⟩
  have hTW : ∀ a : E, a ∈ W → T a = a := by
    intro a ha
    obtain ⟨y, hy⟩ := ha
    rw [← hy]
    exact hT y
  have hdecomp : ∀ x : E, x = projW x + (x - projW x) := fun x => by simp [projW]
  have hnorm_decomp : ∀ x : E, ‖x‖ * ‖x‖ =
      ‖projW x‖ * ‖projW x‖ + ‖x - projW x‖ * ‖x - projW x‖ := by
    intro x
    have h1 : projW x ∈ W := Submodule.starProjection_apply_mem W x
    have h2 : x - projW x ∈ Wᗮ := Submodule.sub_starProjection_mem_orthogonal x
    have hortho : ⟪projW x, x - projW x⟫_ℂ = 0 :=
      Submodule.inner_right_of_mem_orthogonal h1 h2
    conv_lhs => rw [hdecomp x]
    exact norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hortho
  -- B for z in Wᗮ: Bz := projW (T z); note T z = Bz since Tz ∈ W
  have hTB : ∀ z : E, T z = projW (T z) := by
    intro z
    exact (Submodule.starProjection_eq_self_iff.mpr (hmemW z)).symm
  -- maximise ‖B z‖ over unit sphere of Wᗮ
  -- set b := max value
  obtain ⟨z0, hz0mem, hz0norm, hz0max⟩ :
      ∃ z0 : E, z0 ∈ Wᗮ ∧ ‖z0‖ = 1 ∧ ∀ z : E, z ∈ Wᗮ → ‖z‖ = 1 → ‖projW (T z)‖ ≤ ‖projW (T z0)‖ := by
    -- nonempty: pick nonzero in Wᗮ
    obtain ⟨w, hw⟩ : ∃ w : E, w ∈ Wᗮ ∧ w ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      exact hWp (by rw [Submodule.eq_bot_iff]; exact hcon)
    have hne : (Metric.sphere (0 : E) 1 ∩ Wᗮ : Set E).Nonempty := by
      refine ⟨(‖w‖⁻¹ : ℂ) • w, ?_, ?_⟩
      · simp only [Metric.mem_sphere, dist_zero_right]
        exact norm_smul_inv_norm hw.2
      · exact Submodule.smul_mem _ _ hw.1
    have hcompact : IsCompact (Metric.sphere (0 : E) 1 ∩ (Wᗮ : Set E)) := by
      have h1 : IsCompact (Metric.sphere (0 : E) 1) := isCompact_sphere _ _
      have h2 : IsClosed (Wᗮ : Set E) := by exact Submodule.isClosed_orthogonal W
      exact h1.inter_right h2
    obtain ⟨z0, hz0, hz0max⟩ := hcompact.exists_isMaxOn hne
      (f := fun z => ‖projW (T z)‖) (by fun_prop)
    refine ⟨z0, hz0.2, ?_, ?_⟩
    · have : z0 ∈ Metric.sphere (0 : E) 1 := hz0.1
      simpa [Metric.sphere] using this
    · intro z hzw hznorm
      exact hz0max ⟨by simpa [Metric.sphere] using hznorm, hzw⟩
  set b : ℝ := ‖projW (T z0)‖ with hbdef
  have hb_nonneg : 0 ≤ b := norm_nonneg _
  -- bound for arbitrary unit-ish z in Wᗮ: ‖projW (T z)‖ ≤ b * ‖z‖
  have hBbound : ∀ z : E, z ∈ Wᗮ → ‖projW (T z)‖ ≤ b * ‖z‖ := by
    intro z hz
    by_cases hz0' : z = 0
    · simp [hz0', hb_nonneg]
    · have h1 : ‖projW (T ((‖z‖⁻¹ : ℂ) • z))‖ ≤ b := by
        have h := hz0max ((‖z‖⁻¹ : ℂ) • z) (Submodule.smul_mem _ _ hz) (norm_smul_inv_norm hz0')
        exact h
      have h2 : ‖projW (T ((‖z‖⁻¹ : ℂ) • z))‖ = ‖z‖⁻¹ * ‖projW (T z)‖ := by
        rw [map_smul, map_smul, norm_smul]
        simp [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hz0'))]
      rw [h2] at h1
      have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0'
      calc ‖projW (T z)‖ = ‖z‖ * (‖z‖⁻¹ * ‖projW (T z)‖) := by field_simp
        _ ≤ ‖z‖ * b := by gcongr
        _ = b * ‖z‖ := by ring
  -- identity: Tx = projW x + projW (T (x - projW x)), and (1-T)x components
  have hTx : ∀ x : E, T x = projW x + projW (T (x - projW x)) := by
    intro x
    have hx : T x = T (projW x) + T (x - projW x) := by
      have h : T x = T (projW x + (x - projW x)) := congrArg T (hdecomp x)
      rw [h, map_add]
    rw [hx, hTW _ (Submodule.starProjection_apply_mem W x), hTB (x - projW x)]
    have hfix : projW (projW (T (x - projW x))) = projW (T (x - projW x)) :=
      Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem W _)
    rw [hfix]
  -- norm squared of S x
  have hSsq : ∀ x : E, ‖(ContinuousLinearMap.id ℂ E - T) x‖ * ‖(ContinuousLinearMap.id ℂ E - T) x‖ =
      ‖projW (T (x - projW x))‖ * ‖projW (T (x - projW x))‖ +
      ‖x - projW x‖ * ‖x - projW x‖ := by
    intro x
    set a := projW x
    set c := x - projW x
    set d := projW (T c)
    have hSx' : (ContinuousLinearMap.id ℂ E - T) x = c - d := by
      show (ContinuousLinearMap.id ℂ E - T) x =
        (x - projW x) - projW (T (x - projW x))
      simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.id_apply]
      rw [hTx x]
      abel
    -- ⟪d, c⟫ = 0 : d ∈ W, c ∈ Wᗮ
    have hdW : d ∈ W := Submodule.starProjection_apply_mem W _
    have hcWp : c ∈ Wᗮ := Submodule.sub_starProjection_mem_orthogonal x
    have hortho : ⟪d, c⟫_ℂ = 0 := Submodule.inner_right_of_mem_orthogonal hdW hcWp
    rw [hSx']
    -- ‖c - d‖² = ‖d‖²+‖c‖² via orthogonality of -d and c
    have hneg : ⟪(-d), c⟫_ℂ = 0 := by simp [hortho]
    have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (-d) c hneg
    simp only [norm_neg] at h
    have hcd : c - d = -d + c := by abel
    rw [hcd]
    exact h
  -- upper bounds: ‖T‖ ≤ √(1+b²), ‖S‖ ≤ √(1+b²)   [in squared form via opNorm_le_bound with M = √(1+b²)]
  have hsqrt_nonneg : 0 ≤ Real.sqrt (1 + b * b) := Real.sqrt_nonneg _
  have hsqrt_sq : Real.sqrt (1 + b * b) * Real.sqrt (1 + b * b) = 1 + b * b :=
    Real.mul_self_sqrt (by positivity)
  have hTbound : ∀ x : E, ‖T x‖ ≤ Real.sqrt (1 + b * b) * ‖x‖ := by
    intro x
    -- ‖Tx‖² ≤ (1+b²)‖x‖², then sqrt
    have h1 : ‖T x‖ * ‖T x‖ ≤ (1 + b * b) * (‖x‖ * ‖x‖) := by
      set a := projW x
      set c := x - projW x
      set d := projW (T c)
      have hTx' : T x = a + d := hTx x
      have hd_le : ‖d‖ ≤ b * ‖c‖ := hBbound c (Submodule.sub_starProjection_mem_orthogonal x)
      have ha_nonneg : 0 ≤ ‖a‖ := norm_nonneg _
      have hc_nonneg : 0 ≤ ‖c‖ := norm_nonneg _
      have htri : ‖T x‖ ≤ ‖a‖ + b * ‖c‖ := by
        rw [hTx']
        exact (norm_add_le a d).trans (by gcongr)
      have hcs : (‖a‖ + b * ‖c‖) * (‖a‖ + b * ‖c‖) ≤ (1 + b * b) * (‖a‖ * ‖a‖ + ‖c‖ * ‖c‖) := by
        -- (u + b v)² ≤ (1+b²)(u²+v²)  ⟺ (bu - v)² ≥ 0 expanded
        have h : 0 ≤ (b * ‖a‖ - ‖c‖) * (b * ‖a‖ - ‖c‖) := mul_self_nonneg _
        nlinarith [h]
      have hnormx : ‖x‖ * ‖x‖ = ‖a‖ * ‖a‖ + ‖c‖ * ‖c‖ := hnorm_decomp x
      calc ‖T x‖ * ‖T x‖ ≤ (‖a‖ + b * ‖c‖) * (‖a‖ + b * ‖c‖) := by
            exact mul_le_mul htri htri (norm_nonneg _) (add_nonneg (norm_nonneg _) (mul_nonneg hb_nonneg (norm_nonneg _)))
        _ ≤ (1 + b * b) * (‖a‖ * ‖a‖ + ‖c‖ * ‖c‖) := hcs
        _ = (1 + b * b) * (‖x‖ * ‖x‖) := by rw [hnormx]
    -- take sqrt
    have h2 : ‖T x‖ * ‖T x‖ ≤ (Real.sqrt (1 + b * b) * ‖x‖) * (Real.sqrt (1 + b * b) * ‖x‖) := by
      rw [← hsqrt_sq] at h1
      calc ‖T x‖ * ‖T x‖ ≤ (Real.sqrt (1 + b * b) * Real.sqrt (1 + b * b)) * (‖x‖ * ‖x‖) := h1
        _ = (Real.sqrt (1 + b * b) * ‖x‖) * (Real.sqrt (1 + b * b) * ‖x‖) := by ring
    have e1 : ‖T x‖ = Real.sqrt (‖T x‖ * ‖T x‖) := (Real.sqrt_mul_self (norm_nonneg _)).symm
    have e2 : Real.sqrt (1 + b * b) * ‖x‖ = Real.sqrt ((Real.sqrt (1 + b * b) * ‖x‖) * (Real.sqrt (1 + b * b) * ‖x‖)) :=
      (Real.sqrt_mul_self (by positivity)).symm
    rw [e1, e2]
    exact Real.sqrt_le_sqrt h2
  have hSbound : ∀ x : E, ‖(ContinuousLinearMap.id ℂ E - T) x‖ ≤ Real.sqrt (1 + b * b) * ‖x‖ := by
    intro x
    have h1 : ‖(ContinuousLinearMap.id ℂ E - T) x‖ * ‖(ContinuousLinearMap.id ℂ E - T) x‖ ≤
        (1 + b * b) * (‖x‖ * ‖x‖) := by
      set c := x - projW x
      set d := projW (T c)
      have hd_le : ‖d‖ ≤ b * ‖c‖ := hBbound c (Submodule.sub_starProjection_mem_orthogonal x)
      have hcsq : ‖d‖ * ‖d‖ ≤ (b * ‖c‖) * (b * ‖c‖) :=
        mul_le_mul hd_le hd_le (norm_nonneg _) (mul_nonneg hb_nonneg (norm_nonneg _))
      rw [hSsq x]
      have hnormx : ‖x‖ * ‖x‖ = ‖projW x‖ * ‖projW x‖ + ‖c‖ * ‖c‖ := hnorm_decomp x
      have ha2 : 0 ≤ ‖projW x‖ * ‖projW x‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
      nlinarith [hcsq, ha2, hnormx, mul_nonneg (show (0:ℝ) ≤ 1 + b*b by positivity) ha2]
    have h2 : ‖(ContinuousLinearMap.id ℂ E - T) x‖ * ‖(ContinuousLinearMap.id ℂ E - T) x‖ ≤
        (Real.sqrt (1 + b * b) * ‖x‖) * (Real.sqrt (1 + b * b) * ‖x‖) := by
      rw [← hsqrt_sq] at h1
      calc ‖(ContinuousLinearMap.id ℂ E - T) x‖ * ‖(ContinuousLinearMap.id ℂ E - T) x‖
          ≤ (Real.sqrt (1 + b * b) * Real.sqrt (1 + b * b)) * (‖x‖ * ‖x‖) := h1
        _ = (Real.sqrt (1 + b * b) * ‖x‖) * (Real.sqrt (1 + b * b) * ‖x‖) := by ring
    have e1 : ‖(ContinuousLinearMap.id ℂ E - T) x‖ = Real.sqrt (‖(ContinuousLinearMap.id ℂ E - T) x‖ * ‖(ContinuousLinearMap.id ℂ E - T) x‖) := (Real.sqrt_mul_self (norm_nonneg _)).symm
    have e2 : Real.sqrt (1 + b * b) * ‖x‖ = Real.sqrt ((Real.sqrt (1 + b * b) * ‖x‖) * (Real.sqrt (1 + b * b) * ‖x‖)) :=
      (Real.sqrt_mul_self (by positivity)).symm
    rw [e1, e2]
    exact Real.sqrt_le_sqrt h2
  have hTle : ‖T‖ ≤ Real.sqrt (1 + b * b) :=
    ContinuousLinearMap.opNorm_le_bound _ hsqrt_nonneg hTbound
  have hSle : ‖ContinuousLinearMap.id ℂ E - T‖ ≤ Real.sqrt (1 + b * b) :=
    ContinuousLinearMap.opNorm_le_bound _ hsqrt_nonneg hSbound
  -- lower bound for S: vector z0 with projW z0 = 0 (z0∈Wᗮ), ‖z0‖=1
  have hz0proj : projW z0 = 0 := by
    have h := Submodule.eq_starProjection_of_mem_orthogonal' (u := z0) (v := (0:E)) (z := z0)
      (Submodule.zero_mem W) hz0mem (by simp)
    simpa [projW] using h
  have hSge : Real.sqrt (1 + b * b) ≤ ‖ContinuousLinearMap.id ℂ E - T‖ := by
    have hnorm_eq : ‖(ContinuousLinearMap.id ℂ E - T) z0‖ * ‖(ContinuousLinearMap.id ℂ E - T) z0‖ =
        1 + b * b := by
      rw [hSsq z0]
      simp only [hz0proj, hz0norm, hbdef, sub_zero]
      ring
    have hle := ContinuousLinearMap.le_opNorm (ContinuousLinearMap.id ℂ E - T) z0
    rw [hz0norm, mul_one] at hle
    -- ‖S z0‖ = sqrt((‖S z0‖)²) = sqrt(1+b²)
    have hle2 : Real.sqrt (1 + b * b) = ‖(ContinuousLinearMap.id ℂ E - T) z0‖ := by
      rw [← hnorm_eq]
      exact Real.sqrt_mul_self (norm_nonneg _)
    rw [hle2]
    exact hle
  -- lower bound for T: vector x1 = (1/√(1+b²))•(unit part) + (b/√(1+b²))•z0 scaled suitably; simpler: use z := a + t•z0 with a chosen along d0=projW(T z0)
  have hTge : Real.sqrt (1 + b * b) ≤ ‖T‖ := by
    by_cases hbpos : b = 0
    · -- then sqrt = 1; T fixes nonzero W vector of norm1... take unit in W
      obtain ⟨w, hwW, hwne⟩ : ∃ w : E, w ∈ W ∧ w ≠ 0 := by
        by_contra hcon
        push_neg at hcon
        exact hW (by rw [Submodule.eq_bot_iff]; exact hcon)
      have hw1norm : ‖((‖w‖⁻¹ : ℝ) : ℂ) • w‖ = 1 := by
        rw [norm_smul]; simp [hwne]
      have hnormw : ‖T (((‖w‖⁻¹ : ℝ) : ℂ) • w)‖ = 1 := by
        rw [hTW _ (Submodule.smul_mem _ _ hwW)]
        exact hw1norm
      have hle := ContinuousLinearMap.le_opNorm T (((‖w‖⁻¹ : ℝ) : ℂ) • w)
      rw [hw1norm, mul_one, hnormw] at hle
      have hs0 : Real.sqrt (1 + b * b) = 1 := by simp [hbpos]
      rw [hs0]
      exact hle
    · have hbpos' : 0 < b := lt_of_le_of_ne hb_nonneg (Ne.symm hbpos)
      set d0 : E := projW (T z0) with hd0def
      have hd0norm : ‖d0‖ = b := rfl
      set s : ℝ := Real.sqrt (1 + b * b) with hsdef
      have hspos : 0 < s := Real.sqrt_pos.mpr (by positivity)
      set u : E := (b⁻¹ : ℝ) • d0 with hudef
      have huW : u ∈ W := by
        apply Submodule.smul_mem
        exact Submodule.starProjection_apply_mem W _
      have hunorm : ‖u‖ = 1 := by
        rw [hudef, norm_smul, hd0norm]
        simp [abs_of_pos hbpos', hbpos]
      -- x1 = (s⁻¹)•u + (b*s⁻¹)•z0  (real scalars cast to ℂ via •)
      set x1 : E := (s⁻¹ : ℂ) • u + ((b * s⁻¹ : ℝ) : ℂ) • z0 with hx1def
      have hx1norm : ‖x1‖ = 1 := by
        have hortho : ⟪(s⁻¹ : ℂ) • u, ((b * s⁻¹ : ℝ) : ℂ) • z0⟫_ℂ = 0 := by
          rw [inner_smul_left, inner_smul_right]
          have : ⟪u, z0⟫_ℂ = 0 := Submodule.inner_right_of_mem_orthogonal huW hz0mem
          simp [this]
        have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero ((s⁻¹ : ℂ) • u) (((b * s⁻¹ : ℝ) : ℂ) • z0) hortho
        have hnorms : ‖(s⁻¹ : ℂ) • u‖ * ‖(s⁻¹ : ℂ) • u‖ + ‖((b * s⁻¹ : ℝ) : ℂ) • z0‖ * ‖((b * s⁻¹ : ℝ) : ℂ) • z0‖ = 1 := by
          have e1 : ‖(s⁻¹ : ℂ) • u‖ = s⁻¹ := by
            rw [norm_smul, hunorm, mul_one]
            simp [abs_of_pos hspos]
          have e2 : ‖((b * s⁻¹ : ℝ) : ℂ) • z0‖ = b * s⁻¹ := by
            rw [norm_smul, hz0norm, mul_one]
            simp only [Complex.norm_real, Real.norm_eq_abs]
            rw [abs_of_nonneg (mul_nonneg hb_nonneg (inv_nonneg.mpr hspos.le))]
          rw [e1, e2]
          have hs2 : s * s = 1 + b * b := by
            have := hsqrt_sq
            rwa [hsdef] at this ⊢
          have hsne : s ≠ 0 := ne_of_gt hspos
          field_simp
          nlinarith [hs2]
        rw [hx1def]
        have := h.trans hnorms
        -- ‖x1‖ * ‖x1‖ = 1 → ‖x1‖ = 1
        have hnn : 0 ≤ ‖x1‖ := norm_nonneg _
        nlinarith [this, hnn, sq_nonneg (‖x1‖ - 1)]
      have hTx1 : T x1 = (s⁻¹ : ℂ) • u + ((b * s⁻¹ : ℝ) : ℂ) • d0 := by
        have hTz0 : T z0 = d0 := (Submodule.starProjection_eq_self_iff.mpr (hmemW z0)).symm
        show T ((s⁻¹ : ℂ) • u + ((b * s⁻¹ : ℝ) : ℂ) • z0) = _
        rw [map_add]
        congr 1
        · rw [map_smul, hTW _ huW]
        · rw [map_smul, hTz0]
      have hTx1norm : ‖T x1‖ = s := by
        have hcol : T x1 = ((s⁻¹ * b⁻¹ + b * s⁻¹ : ℝ) : ℂ) • d0 := by
          rw [hTx1]
          have hu_eq : u = ((b⁻¹ : ℝ) : ℂ) • d0 := by
            rw [hudef]
            exact (RCLike.real_smul_eq_coe_smul (K := ℂ) (r := b⁻¹) (x := d0)).symm
          rw [hu_eq, smul_smul, ← add_smul]
          congr 1
          push_cast
          ring
        rw [hcol, norm_smul, hd0norm]
        simp only [Complex.norm_real]
        have hs2 : s * s = 1 + b * b := hsqrt_sq
        have hsne : s ≠ 0 := ne_of_gt hspos
        have hbne : b ≠ 0 := hbpos
        have hcoeff : |(s⁻¹ * b⁻¹ + b * s⁻¹ : ℝ)| * b = s := by
          rw [abs_of_nonneg (by positivity)]
          field_simp
          nlinarith [hs2, hspos]
        exact hcoeff
      have hle := ContinuousLinearMap.le_opNorm T x1
      rw [hx1norm, mul_one, hTx1norm] at hle
      exact hle
  exact (le_antisymm hTle hTge).trans (le_antisymm hSle hSge).symm



theorem lemma_8_proved {N : ℕ} (P : Matrix (Fin N) (Fin N) ℂ)
    (hP : P * P = P) (h0 : P ≠ 0) (h1 : P ≠ 1) :
    QObliqueEig.specNorm P = QObliqueEig.specNorm (1 - P) := by
  classical
  set T : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N) := op P with hTdef
  have hTid : ∀ x, T (T x) = T x := by
    intro x
    have h : (op P).comp (op P) = op P := by rw [← op_mul, hP]
    exact DFunLike.congr_fun h x
  have hWne : (LinearMap.range (T : EuclideanSpace ℂ (Fin N) →ₗ[ℂ] EuclideanSpace ℂ (Fin N))) ≠ ⊥ := by
    intro hbot
    apply h0
    ext i j
    have hT0 : (T : EuclideanSpace ℂ (Fin N) →ₗ[ℂ] EuclideanSpace ℂ (Fin N)) = 0 := by
      rw [← LinearMap.range_eq_bot]; exact hbot
    have hx : T (EuclideanSpace.single j 1) = 0 := by
      have : (T : EuclideanSpace ℂ (Fin N) →ₗ[ℂ] EuclideanSpace ℂ (Fin N)) (EuclideanSpace.single j 1) = 0 := by rw [hT0]; rfl
      exact this
    have heq := congrArg (WithLp.ofLp (p := 2)) hx
    have h2 := congrFun heq i
    simp only [T, op, Matrix.toEuclideanLin_apply, EuclideanSpace.single] at h2
    simpa [Matrix.col_apply] using h2
  have hWpne : (LinearMap.range (T : EuclideanSpace ℂ (Fin N) →ₗ[ℂ] EuclideanSpace ℂ (Fin N)))ᗮ ≠ ⊥ := by
    intro hbot
    apply h1
    have hWtop : LinearMap.range (T : EuclideanSpace ℂ (Fin N) →ₗ[ℂ] EuclideanSpace ℂ (Fin N)) = ⊤ := by
      have h := Submodule.orthogonal_orthogonal (LinearMap.range (T : EuclideanSpace ℂ (Fin N) →ₗ[ℂ] EuclideanSpace ℂ (Fin N)))
      rw [hbot] at h
      simpa using h.symm
    have hTid2 : ∀ x, T x = x := by
      intro x
      have hx : x ∈ LinearMap.range (T : EuclideanSpace ℂ (Fin N) →ₗ[ℂ] EuclideanSpace ℂ (Fin N)) := by rw [hWtop]; trivial
      obtain ⟨y, hy⟩ := hx
      rw [← hy]
      exact hTid y
    ext i j
    have hx := hTid2 (EuclideanSpace.single j 1)
    have hxi : P.col j i = (PiLp.single (β := fun _ : Fin N => ℂ) 2 j (1 : ℂ)) i := by
      have heq := congrArg (WithLp.ofLp (p := 2)) hx
      have h2 := congrFun heq i
      simpa [T, op, Matrix.toEuclideanLin_apply, EuclideanSpace.single, Matrix.col_apply] using h2
    by_cases hij : i = j
    · subst hij
      simp [Matrix.one_apply, PiLp.single_apply] at hxi ⊢
      exact hxi
    · simp [Matrix.one_apply, hij, PiLp.single_apply] at hxi ⊢
      exact hxi
  haveI : Nonempty (Fin N) := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    apply h0
    ext i j
    exact (hne.false i).elim
  haveI : Nontrivial (EuclideanSpace ℂ (Fin N)) := by
    obtain ⟨i⟩ := ‹Nonempty (Fin N)›
    exact ⟨EuclideanSpace.single i 1, 0, by simp [EuclideanSpace.single]⟩
  have hnorm := norm_idempotent_eq T hTid hWne hWpne
  -- translate back
  have e1 : QObliqueEig.specNorm P = ‖T‖ := rfl
  have e2 : QObliqueEig.specNorm (1 - P) = ‖ContinuousLinearMap.id ℂ _ - T‖ := by
    rw [specNorm_eq_op, op_sub, op_one]
  rw [e1, e2]
  exact hnorm

end QObliqueEig158

namespace QObliqueEig

theorem lemma_8 {N : ℕ} (P : Matrix (Fin N) (Fin N) ℂ) (hP : P * P = P) (h0 : P ≠ 0)
    (h1 : P ≠ 1) :
    specNorm P = specNorm (1 - P) :=
  QObliqueEig158.lemma_8_proved P hP h0 h1

end QObliqueEig

set_option autoImplicit false in
theorem solution {N : ℕ} (P : Matrix (Fin N) (Fin N) ℂ) (hP : P * P = P) (h0 : P ≠ 0)
    (h1 : P ≠ 1) :
    QObliqueEig.specNorm P = QObliqueEig.specNorm (1 - P) :=
  QObliqueEig.lemma_8 P hP h0 h1
