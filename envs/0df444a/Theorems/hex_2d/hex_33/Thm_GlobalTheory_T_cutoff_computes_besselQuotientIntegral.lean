-- Prove2me | Theorems.hex_2d.hex_33.Thm_GlobalTheory_T_cutoff_computes_besselQuotientIntegral
-- name    : GlobalTheory.T.cutoff_computes_besselQuotientIntegral
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T02:28:35.145472+00:00
-- url     : https://prove2.me/theorems/2d33ab59-13aa-5ccb-913d-e3d26e1ff47f
-- title:
--   T: cutoff computes bessel Quotient Integral
-- statement:
--   The T construction uses the cutoff computes bessel Quotient Integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CutoffComputesBesselQuotientIntegralStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CutoffComputesBesselQuotientIntegralStatement.lean#L7-L8

import Mathlib
import Definitions.hex_48.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CutoffComputesBesselQuotientIntegral
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_e7.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CutoffComputesBesselQuotientIntegralStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.cutoff_computes_besselQuotientIntegral : ∀ (k r : ℕ) (R : Set (Mat k r)) (μG μR ν : Measure (Mt k r)), IsClosedSub k r R → IsHaarOn (GG k r) μG → IsHaarOn R μR → IsUnimod R μR → IsQuotMeas μG μR ν → ν {x | Matrix.of x ∉ GG k r} = 0 ∧ (∀ A : Set (Mt k r), MeasurableSet A → (∀ ρ ∈ R, ∀ x, Matrix.of x ∈ GG k r → (lmulM ρ x ∈ A ↔ x ∈ A)) → μG A = 0 → ν A = 0) ∧ ∃ φ, SubCut (GG k r) μR φ ∧ ∀ F : Mt k r → ℝ≥0∞, Measurable F → (∀ ρ ∈ R, ∀ x, Matrix.of x ∈ GG k r → F (lmulM ρ x) = F x) → ∫⁻ x, F x ∂ν = ∫⁻ x, φ x * F x ∂μG := by sorry
