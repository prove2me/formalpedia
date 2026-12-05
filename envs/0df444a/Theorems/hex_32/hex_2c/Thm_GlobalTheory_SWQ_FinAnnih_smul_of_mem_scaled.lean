-- Prove2me | Theorems.hex_32.hex_2c.Thm_GlobalTheory_SWQ_FinAnnih_smul_of_mem_scaled
-- name    : GlobalTheory.SWQ.FinAnnih.smul_of_mem_scaled
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T10:45:59.792191+00:00
-- url     : https://prove2.me/theorems/322c0e87-a8cb-5641-bc81-57b518074cec
-- title:
--   Fin Annih: smul of mem scaled
-- statement:
--   The Fin Annih construction uses the smul of mem scaled property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/FiniteAdeleVectorAnnihilatorsCompactOpenBasis.lean#L110-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/FiniteAdeleVectorAnnihilatorsCompactOpenBasis.lean#L110-L115

import Mathlib
import Definitions.hex_9a.hex_98.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DecayZero
import Definitions.hex_0a.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalComponentsNontrivialAdelicCharacter
import Definitions.hex_2d.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsPosNatMemOpenAdeleSubgroup
import Definitions.hex_c4.hex_19.Def_Formalism_LocalToGlobal_Columns_RecLevelTop
import Definitions.hex_68.hex_e8.Def_GroundTheory_GlobalFields_TateThesis_NoSmallSubgroups
import Definitions.hex_a6.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FiniteAdeleVectorAnnihilatorsCompactOpenBasis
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

theorem GlobalTheory.SWQ.FinAnnih.smul_of_mem_scaled {N : ℕ} (n : ℕ) (hn : 0 < n) (u : Fin N → Af F) (hu : ∀ l, u l ∈ scaled (F := F) n) :
    ∃ z : Fin N → Af F, (∀ l, z l ∈ Formalism.UG.intAd F) ∧ u = (n : Af F) • z := by sorry
