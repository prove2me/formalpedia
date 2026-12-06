-- Prove2me | Theorems.hex_22.hex_d3.Thm_GlobalTheory_WeilTypeChar_exists_weil_char
-- name    : GlobalTheory.WeilTypeChar.exists_weil_char
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T04:08:49.290624+00:00
-- url     : https://prove2.me/theorems/22d33279-e526-58ed-97f1-a5a05ba11d9e
-- title:
--   Weil Type Char: exists weil char
-- statement:
--   The Weil Type Char construction uses the exists weil char property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitaryHeckeCharacterPhaseTypeCm.lean#L69-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitaryHeckeCharacterPhaseTypeCm.lean#L69-L98

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ad.hex_95.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumF
import Definitions.hex_2a.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitaryCharOfOpenSubgroupAndHom
import Definitions.hex_16.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousUnitaryOneParameterRealPlaceComponent
import Definitions.hex_3b.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LagrangianEvaluationTranslation
import Definitions.hex_fc.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmTypeUnitPhaseProdEqOneOfCongruentOneStatement
import Definitions.hex_17.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOpenIdeleSubgroupCongruenceModQStatement
import Definitions.hex_48.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryHeckeCharacterPhaseTypeCm
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF
noncomputable section
open GlobalTheory GlobalTheory.WeilTypeChar
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.WeilTypeChar.exists_weil_char : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E),
    B.IsGood σ → ∃ ξ : (AF F ⊗[F] E)ˣ →* Circle, IsHeckeCharF ξ ∧ HasExp B.emb ξ (fun _ => 1) := by sorry
