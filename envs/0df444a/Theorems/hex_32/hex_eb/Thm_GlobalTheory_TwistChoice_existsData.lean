-- Prove2me | Theorems.hex_32.hex_eb.Thm_GlobalTheory_TwistChoice_existsData
-- name    : GlobalTheory.TwistChoice.existsData
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:46:58.717233+00:00
-- url     : https://prove2.me/theorems/32ebd241-a69c-5c21-91c6-90e5ffd7eb92
-- title:
--   Twist Choice: exists Data
-- statement:
--   The Twist Choice construction uses the exists Data property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsTiedChoiceOfReads.lean#L106-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsTiedChoiceOfReads.lean#L106-L137

import Mathlib
import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_9f.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsNeSame
import Definitions.hex_aa.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTiedChoiceOfReads
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions
open scoped TensorProduct
open GlobalTheory GlobalTheory.TwistChoice
variable {D : D7}

theorem GlobalTheory.TwistChoice.existsData (E : IntegralHeckeForms.XD D) (N0 : D.ntw.Tw → ℕ) (hconds : IntegralHeckeForms.aux₃ D (BlochKatoReduction.bk0 D) E N0) (hS : TwistedPairSettingHyps D)
    (hR : FullRank D E) (hT : IntegralHeckeForms.adm7 D E) (hc : TwCoverPair D) (hG : IsGalois ℚ ↥D.LL0) : ExistsData D E N0 := by sorry
