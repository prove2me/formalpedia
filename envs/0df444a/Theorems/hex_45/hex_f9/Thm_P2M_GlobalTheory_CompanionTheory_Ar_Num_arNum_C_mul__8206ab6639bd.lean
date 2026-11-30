-- Prove2me | Theorems.hex_45.hex_f9.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Num_arNum_C_mul__8206ab6639bd
-- name    : P2M_GlobalTheory_CompanionTheory_Ar_Num_arNum_C_mul__8206ab6639bd
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T10:31:03.4155+00:00
-- url     : https://prove2.me/theorems/45f925f6-8552-5543-921c-8fbc35d87e12
-- title:
--   P2 M Global Theory Companion Theory Ar Num ar Num C mul  8206ab6639bd: P2 M Global Theory Companion Theory Ar Num ar Num C mul  8206ab6639bd
-- statement:
--   The P2 M Global Theory Companion Theory Ar Num ar Num C mul  8206ab6639bd construction uses the P2 M Global Theory Companion Theory Ar Num ar Num C mul  8206ab6639bd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/MassFormulaConjugationAction.lean#L33-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/MassFormulaConjugationAction.lean#L33-L42

import Mathlib
import Definitions.hex_78.hex_97.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_LocalAtPlaces
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_ba.hex_73.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CardCount
import Definitions.hex_43.hex_31.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_MassFormulaConjugationAction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GroundTheory.Heights₂.Heights.NumbersDVR GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top GroundTheory.Heights₂.Heights.ModelLeaves
open ReciprocityTheory.ChartRestriction.G.Geo (HermLine IsSmoothHerm IsArithVar IsHorizontal mcPts mCoordIdeal IsIntersectionFamily IsIntersectionSystem IntersectionSystem ptsIntegral geoNum charOf recR arInt ChartBundle chartRing)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num
variable {K : Type} [Fintype K] {ι : K → Type} {σ : Type}
  (I : Ideal (MvPolynomial (Σ k, ι k) ℤ) → (n : ℕ) → (Fin n → HermLine ι) → ℝ)
  (P : Ideal (MvPolynomial (Σ k, ι k) ℤ)) (A : σ → HermLine ι)

theorem P2M_GlobalTheory_CompanionTheory_Ar_Num_arNum_C_mul__8206ab6639bd (c : ℝ) (H : MvPolynomial σ ℝ) :
    arNum I P A (C c * H) = c * arNum I P A H := by sorry

alias «GlobalTheory».«CompanionTheory».«Ar».«Num».«arNum_C_mul'» := P2M_GlobalTheory_CompanionTheory_Ar_Num_arNum_C_mul__8206ab6639bd
