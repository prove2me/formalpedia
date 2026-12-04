-- Prove2me | Theorems.hex_26.hex_1a.Thm_GlobalTheory_SWQ_FinAnnih_local_bound
-- name    : GlobalTheory.SWQ.FinAnnih.local_bound
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T10:29:01.161569+00:00
-- url     : https://prove2.me/theorems/261a92ce-1dd5-51b3-9480-fbc1754402c8
-- title:
--   Fin Annih: local bound
-- statement:
--   The Fin Annih construction uses the local bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/FiniteAdeleVectorAnnihilatorsCompactOpenBasis.lean#L174-L190
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/FiniteAdeleVectorAnnihilatorsCompactOpenBasis.lean#L174-L190

import Mathlib
import Definitions.hex_9a.hex_98.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DecayZero
import Definitions.hex_0a.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalComponentsNontrivialAdelicCharacter
import Definitions.hex_2d.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsPosNatMemOpenAdeleSubgroup
import Definitions.hex_c4.hex_19.Def_Formalism_LocalToGlobal_Columns_RecLevelTop
import Definitions.hex_68.hex_e8.Def_GroundTheory_GlobalFields_TateThesis_NoSmallSubgroups
import Definitions.hex_a6.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FiniteAdeleVectorAnnihilatorsCompactOpenBasis
import Theorems.hex_66.hex_0d.Thm_GlobalTheory_LocalNormBound_local_bound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Topology Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx GlobalTheory.SWQ
open scoped TensorProduct NNReal ENNReal
noncomputable section
open GlobalTheory GlobalTheory.SWQ GlobalTheory.SWQ.FinAnnih
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.SWQ.FinAnnih.local_bound (ψ : AddChar (AF F) ℂ) (v : HeightOneSpectrum (𝓞 F)) (hv : ∃ y, psiV F ψ v y ≠ 1) :
    ∃ R : ℝ, ∀ y : Fv F v, (∀ t ∈ v.adicCompletionIntegers F, psiV F ψ v (y * t) = 1) → ‖y‖ ≤ R := by sorry
