-- Prove2me | Theorems.hex_09.hex_9e.Thm_Formalism_L2_twGoodAt_of_tied
-- name    : Formalism.L2.twGoodAt_of_tied
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T08:59:46.784611+00:00
-- url     : https://prove2.me/theorems/099eec3c-665d-5778-8d6c-24902d5cdb42
-- title:
--   L2: tw Good At of tied
-- statement:
--   The L2 construction uses the tw Good At of tied property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/Choice.lean#L260-L266
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/Choice.lean#L260-L266

import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_22.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_CommutingEndomorphismPreservesInvariants
import Definitions.hex_e5.hex_b3.Def_Formalism_LocalToGlobal_UnitaryNorms_LeastSplitAuxiliaryPrimeThetaChainSpec
import Definitions.hex_e1.hex_cc.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_WittCoreInclusionMulVecMemLatticeCompletionAtPla
import Definitions.hex_5c.hex_cb.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsGoodPlacesEveryConjugate
import Definitions.hex_b1.hex_91.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_Choice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions
open scoped TensorProduct
open Formalism Formalism.L2
variable {D : D7} {C : NChoice D} {I : TwIn D} {Av : TwAv D}

theorem Formalism.L2.twGoodAt_of_tied (hT : NChoiceTied D C I Av) (hconds : Formalism.MainNotions.IntegralHeckeEveryConjugate D (BlochKatoReduction.bk0 D) I.E I.N0)
    (hW1 : ∀ w, TwistedAt D w → D.ntw.NonzeroIndexPlace (C.twI w))
    (hset : ∀ w, TwistedAt D w → BlochKatoReduction.Gen.SetHyp (BlochKatoReduction.bk0 D) (C.twI w))
    (hI : ∀ w, TwistedAt D w → I.Ok (C.twI w)) : TwGoodAt D C I := by sorry
