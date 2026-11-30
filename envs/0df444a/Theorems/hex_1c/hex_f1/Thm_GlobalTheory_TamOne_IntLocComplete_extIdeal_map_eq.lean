-- Prove2me | Theorems.hex_1c.hex_f1.Thm_GlobalTheory_TamOne_IntLocComplete_extIdeal_map_eq
-- name    : GlobalTheory.TamOne.IntLocComplete.extIdeal_map_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:00:43.780426+00:00
-- url     : https://prove2.me/theorems/1cf1f59f-3bec-5d7b-bdfc-a48f48fe8480
-- title:
--   Int Loc Complete: ext Ideal map eq
-- statement:
--   The Int Loc Complete construction uses the ext Ideal map eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsAdicCompleteLocalExtensionIdeal.lean#L68-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsAdicCompleteLocalExtensionIdeal.lean#L68-L79

import Mathlib
import Definitions.hex_5b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntLocConjIntLocConj
import Definitions.hex_b6.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_GaussRingCompletionRename
import Definitions.hex_91.hex_11.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueAlgEquivOfCompatibleQuotient
import Definitions.hex_91.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAdicCompleteLocalExtensionIdeal
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix
open scoped TensorProduct
open GlobalTheory.TamSU GlobalTheory.SUVol GlobalTheory.UCls GlobalTheory.AdelicU GlobalTheory.TamOne
noncomputable section
open GlobalTheory GlobalTheory.TamOne GlobalTheory.TamOne.IntLocComplete
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
attribute [local instance] ovAlg

theorem GlobalTheory.TamOne.IntLocComplete.extIdeal_map_eq (v : HeightOneSpectrum (𝓞 (maximalRealSubfield E))) :
    (extIdeal v).map (intLocIncl (E := E) v) =
      (IsLocalRing.maximalIdeal (v.adicCompletionIntegers (maximalRealSubfield E))).map
        (algebraMap (v.adicCompletionIntegers (maximalRealSubfield E)) (intLoc (maximalRealSubfield E) E v)) := by sorry
