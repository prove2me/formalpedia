-- Prove2me | Theorems.hex_01.hex_81.Thm_GlobalTheory_FlagBase_LeviInt_lintegral_pi_comp
-- name    : GlobalTheory.FlagBase.LeviInt.lintegral_pi_comp
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T03:42:28.613273+00:00
-- url     : https://prove2.me/theorems/0181ba36-a801-5319-b40f-d78cc9135fdb
-- title:
--   Levi Int: lintegral pi comp
-- statement:
--   The Levi Int construction uses the lintegral pi comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LeviFactorIntegralModIntegralPointsLe.lean#L28-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LeviFactorIntegralModIntegralPointsLe.lean#L28-L117

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_9d.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalUnitaryPointsDiscreteFundamentalDomain
import Definitions.hex_9b.hex_40.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryLatticeStabilizerDetRoot
import Definitions.hex_cb.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralRpowNegChangeOfVariable
import Definitions.hex_6f.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LeftQuotientCovolumeWithDensityDetNormSqStatement
import Definitions.hex_19.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagLeviRealPlacesProductMeasureStatement
import Definitions.hex_92.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsScalarStableLatticeAutomorphismFundamentalStatement
import Definitions.hex_75.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LeviFactorIntegralModIntegralPointsLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase
open GlobalTheory GlobalTheory.FlagBase GlobalTheory.FlagBase.LeviInt

theorem GlobalTheory.FlagBase.LeviInt.lintegral_pi_comp (ρ : Measure ℝ) [SigmaFinite ρ] : ∀ (a : ℕ) (X : Fin a → Type)
    [∀ i, MeasurableSpace (X i)] (ν : ∀ i, Measure (X i)) [∀ i, SigmaFinite (ν i)] (p : ∀ i, X i → ℝ)
    (w : Fin a → ℝ → ENNReal) (s : Fin a → ENNReal), (∀ i, Measurable (p i)) → (∀ i, Measurable (w i)) →
    (∀ i (G : ℝ → ENNReal), Measurable G → ∫⁻ x, G (p i x) ∂ν i = s i * ∫⁻ t, G t * w i t ∂ρ) →
    ∀ F : (Fin a → ℝ) → ENNReal, Measurable F → ∫⁻ z, F (fun i => p i (z i)) ∂Measure.pi ν =
      (∏ i, s i) * ∫⁻ τ, F τ * ∏ i, w i (τ i) ∂Measure.pi fun _ => ρ := by sorry
