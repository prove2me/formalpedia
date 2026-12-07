-- Prove2me | Theorems.hex_11.hex_e6.Thm_PositivityTheory_SiegelWeilFormula_ThetaDictR_PureC_isSB_comp
-- name    : PositivityTheory.SiegelWeilFormula.ThetaDictR.PureC.isSB_comp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:15:08.246663+00:00
-- url     : https://prove2.me/theorems/11e60806-421f-5699-be13-5db2f1386776
-- title:
--   Pure C: is SB comp
-- statement:
--   The Pure C construction uses the is SB comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/ThetaPlaces/CmbVCrdV.lean#L85-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/ThetaPlaces/CmbVCrdV.lean#L85-L88

import Definitions.hex_93.hex_06.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_ThetaPlaces_BasisReprMap
import Definitions.hex_c8.hex_03.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_ThetaPlaces_CmbVCrdV
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix HeckeCharacterZeroLocus.SiegelWeilU
open NumberField IsDedekindDomain Filter
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.ThetaDictR PositivityTheory.SiegelWeilFormula.ThetaDictR.PureC
open PositivityTheory.SiegelWeilFormula.ThetaDictR.PureA
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable (bs : Module.Basis (Fin 2) F E) {m n : ℕ} (u : GL (Fin n) (HeckeCharacterZeroLocus.SiegelWeilU.AF F ⊗[F] E))
  (v : HeightOneSpectrum (𝓞 F))

theorem PositivityTheory.SiegelWeilFormula.ThetaDictR.PureC.isSB_comp (φ : (Fin m × Fin n × Fin 2 → HeckeCharacterZeroLocus.SiegelWeilU.Fv F v) → ℂ)
    (hφ : IsLocallyConstant φ ∧ HasCompactSupport φ) :
    HeckeCharacterZeroLocus.SiegelWeilU.IsSB (fun Y : Fin n → Fin m → HeckeCharacterZeroLocus.SiegelWeilU.Fv F v ⊗[F] E => φ (crdV bs v (toMxV v Y * Av u v))) := by sorry
