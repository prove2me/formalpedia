-- Prove2me | solution 1 for UnitaryProducts.PaperProof.uniformResidual_profile_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:07:41.165829+00:00
-- url     : https://prove2.me/submissions/8a325bc3-4960-4e70-9996-e817ec8851bc

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_14.hex_7f.Def_UnitaryProducts_PaperProof_LocalCell
public import Definitions.hex_80.hex_b4.Def_UnitaryProducts_PaperProof_ThmComparison
public import Definitions.hex_b7.hex_ff.Def_UnitaryProducts_PaperProof_ThmUnitStepsMax
public import Definitions.hex_83.hex_cd.Def_UnitaryProducts_PaperProof_UniformCellGeometry
public import Definitions.hex_d2.hex_4b.Def_UnitaryProducts_PaperProof_UniformCellIntegrals
public import Definitions.hex_ba.hex_0f.Def_UnitaryProducts_Prose_ResidualPointwise
public import Definitions.hex_17.hex_36.Def_UnitaryProducts_Prose_FinalSteps
public import Definitions.hex_03.hex_1d.Def_UnitaryProducts_PaperProof_UniformCells
public import Theorems.hex_06.hex_96.Thm_UnitaryProducts_PaperProof_uniform_corrector_norm_LM
public import Theorems.hex_49.hex_16.Thm_UnitaryProducts_PaperProof_uniformResidual_norm_le
public import Theorems.hex_7a.hex_7d.Thm_UnitaryProducts_Paper_UnitStepsProse_abs_integral_abs_zero
public import Theorems.hex_20.hex_e3.Thm_UnitaryProducts_Paper_UnitStepsProse_clock_bounds
public import Theorems.hex_a5.hex_c6.Thm_UnitaryProducts_Paper_UnitStepsProse_sample_mem
public import Theorems.hex_f8.hex_32.Thm_UnitaryProducts_Paper_UnitStepsProse_scaled_corrector_bound_LM
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Dressed
open UnitaryProducts.Paper UnitaryProducts.Paper.UnitStepsProse
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
attribute [local instance] UnitaryProducts.PaperProof.uniformMeasurableSpace
attribute [local instance] UnitaryProducts.PaperProof.uniformBorelSpace
namespace UnitaryProducts.PaperProof
theorem _root_.solution [NeZero d] {T : ℝ} (hT : 0 ≤ T) {N : ℕ} (hN : 0 < N)
    (H Hd : ℝ → 𝕄) (hH : IsTimeDepHamiltonian H)
    (hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt H (Hd s) (Icc 0 1) s)
    {L M : ℝ}
    (hbd : ∀ s ∈ Icc (0 : ℝ) 1, ‖Hd s‖ ≤ L)
    (hl : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ‖Hd t - Hd s‖ ≤ M * |t - s|)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    {w : ℝ} (hw : w < 2 * π) (hwidth : AllSampleWidth T N H hH w) :
    let Y := uniformCorrectionPiece T N H Hd hH
    let τ := ((N : ℝ) * s - clock (N * s))
    let c₀ := frameBound w-frameBound (w/2)/2
    ‖uniformPieceResidual T N H Y s‖ ≤
      N*(T*M/(N:ℝ)^3)*|(∫ u in (0 : ℝ)..τ, |u|)| +
        N*(T*L/(N:ℝ)^2)*|τ| *(c₀+τ^2/2)*(T*L/(N:ℝ)^2) ∧
    N*(T*M/(N:ℝ)^3)*|(∫ u in (0 : ℝ)..τ, |u|)| +
        N*(T*L/(N:ℝ)^2)*|τ| *(c₀+τ^2/2)*(T*L/(N:ℝ)^2) =
      T/(N:ℝ)^2 * (M*τ^2/2+|τ| *(c₀+τ^2/2)*(T/N)*L^2) := by
  intro Y τ c₀
  have hn : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have habs : |(∫ u in (0 : ℝ)..τ, |u|)| = τ ^ 2 / 2 := abs_integral_abs_zero τ
  rw [habs]
  -- Clear only the mesh denominators; the even profile and its coefficients stay explicit.
  have hprofile :
      N * (T * M / (N : ℝ) ^ 3) * (τ ^ 2 / 2) +
        N * (T * L / (N : ℝ) ^ 2) * |τ| * (c₀ + τ ^ 2 / 2) *
          (T * L / (N : ℝ) ^ 2) =
      T / (N : ℝ) ^ 2 * (M * τ ^ 2 / 2 + |τ| * (c₀ + τ ^ 2 / 2) * (T / N) * L ^ 2) := by
    field_simp
  refine ⟨?_, hprofile⟩
  have hL : 0 ≤ L := (norm_nonneg _).trans (hbd 0 ⟨le_rfl, zero_le_one⟩)
  have hp := uniformResidual_norm_le hT hN H Hd hH hd hbd hl hs
  have hy := uniform_corrector_norm_LM hT N H Hd hH hw hwidth (clock_bounds (N := N) hs)
    (hbd _ (sample_mem (N := N) hs)) (t := (N : ℝ) * s - clock (N * s))
  have hscaled := scaled_corrector_bound_LM hL hy
  apply hp.trans
  have hb := mul_le_mul_of_nonneg_left
    (add_le_add (le_refl (M*|((N : ℝ) * s - clock (N * s))|/2)) (hscaled.1.trans_eq hscaled.2))
    (show 0 ≤ T/(N:ℝ)^2*|((N : ℝ) * s - clock (N * s))| by positivity)
  -- Replace τ² by |τ|² to identify the Taylor and corrector-product contributions.
  exact hb.trans_eq (by
    dsimp [τ, c₀]; rw [← sq_abs (((N : ℝ) * s - clock (N * s)))]; field_simp)
end UnitaryProducts.PaperProof
