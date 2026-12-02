-- Prove2me | solution 1 for UnitaryProducts.PaperProof.finiteSpectralProjector_properties
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:10:20.461317+00:00
-- url     : https://prove2.me/submissions/d582d7ca-3cbc-4bab-994a-02f3d6ecdde9

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_09.hex_97.Def_UnitaryProducts_Prose_WalkLogLocal
public import Definitions.hex_17.hex_36.Def_UnitaryProducts_Prose_FinalSteps
public import Definitions.hex_1b.hex_98.Def_UnitaryProducts_PaperProof_SpectralProofSteps
public import Definitions.hex_1c.hex_ff.Def_UnitaryProducts_PaperProof_ResolventQuadratures
public import Definitions.hex_04.hex_72.Def_UnitaryProducts_PaperProof_LemWalkLog
public import Theorems.hex_df.hex_f0.Thm_UnitaryProducts_Paper_HasLipschitzDerivative_continuousOn
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open Real Complex Set Filter MeasureTheory Matrix
open scoped Topology Matrix.Norms.L2Operator
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.Prose
open UnitaryProducts.Corrector
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
omit [NeZero d]
namespace UnitaryProducts.PaperProof
theorem _root_.solution (U : 𝕄) (z : ℂ) :
    (finiteSpectralProjector U z).IsHermitian ∧
    finiteSpectralProjector U z * finiteSpectralProjector U z =
      finiteSpectralProjector U z := by
  classical
  let e : ℂ → ℂ := fun ζ ↦ if ζ = z then 1 else 0
  have hc := (Matrix.finite_spectrum U).continuousOn e
  constructor
  · change star (cfc e U) = cfc e U
    rw [← cfc_star]
    apply cfc_congr
    intro ζ _
    simp [e]
  · change cfc e U * cfc e U = cfc e U
    rw [← cfc_mul e e U hc hc]
    apply cfc_congr
    intro ζ _
    by_cases h : ζ = z <;> simp [e, h]
end UnitaryProducts.PaperProof
