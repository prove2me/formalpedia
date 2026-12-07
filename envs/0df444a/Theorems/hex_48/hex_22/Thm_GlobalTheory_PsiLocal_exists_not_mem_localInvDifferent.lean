-- Prove2me | Theorems.hex_48.hex_22.Thm_GlobalTheory_PsiLocal_exists_not_mem_localInvDifferent
-- name    : GlobalTheory.PsiLocal.exists_not_mem_localInvDifferent
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:01:02.573145+00:00
-- url     : https://prove2.me/theorems/4822b1ec-8ed4-53bb-b6d4-31b80272aab3
-- title:
--   Psi Local: exists not mem local Inv Different
-- statement:
--   The Psi Local construction uses the exists not mem local Inv Different property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StandardCharContinuousNontrivial.lean#L16-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StandardCharContinuousNontrivial.lean#L16-L37

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_83.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocPt
import Definitions.hex_17.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRealisedOnAdelicSchwartzWeylFourier
import Definitions.hex_bb.hex_42.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharLocal
import Definitions.hex_86.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardCharContinuousNontrivial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped Classical
open GlobalTheory GlobalTheory.PsiLocal
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.PsiLocal.exists_not_mem_localInvDifferent (v : Pl F) :
    ∃ x : Fv F v, x ∉ GroundTheory.Global.localInvDifferent v := by sorry
