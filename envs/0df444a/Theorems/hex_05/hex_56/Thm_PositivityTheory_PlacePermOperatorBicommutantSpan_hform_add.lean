-- Prove2me | Theorems.hex_05.hex_56.Thm_PositivityTheory_PlacePermOperatorBicommutantSpan_hform_add
-- name    : PositivityTheory.PlacePermOperatorBicommutantSpan.hform_add
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T15:37:21.380071+00:00
-- url     : https://prove2.me/theorems/0556c5e9-5c4d-53b5-baa8-1fe8038bf7e9
-- title:
--   Place Perm Operator Bicommutant Span: hform add
-- statement:
--   The Place Perm Operator Bicommutant Span construction uses the hform add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/ThetaDilations/ContinuousPm.lean#L58-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/ThetaDilations/ContinuousPm.lean#L58-L61

import Definitions.hex_cb.hex_c7.Def_Development_WeilBound_CoreStatements_ThetaDilations_ParAlg
import Definitions.hex_0c.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OneVectorCcOfSiegelWeil
import Definitions.hex_0f.hex_29.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorLocallyCompactRingStatement
import Definitions.hex_d6.hex_54.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelesLocallyCompactSecondCountableStatement
import Definitions.hex_2a.hex_1c.Def_Development_WeilBound_CoreStatements_ThetaDilations_ContinuousPm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
noncomputable section
open PositivityTheory PositivityTheory.PlacePermOperatorBicommutantSpan
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  (R : Type) [CommRing R] [Algebra F R]

theorem PositivityTheory.PlacePermOperatorBicommutantSpan.hform_add {K : Type} [CommRing K] {M : ℕ} (s : K →+* K) (J : Matrix (Fin M) (Fin M) K) (x y : Fin M → K) :
    hform s J (x + y) (x + y) = hform s J x x + hform s J x y + hform s J y x + hform s J y y := by sorry
