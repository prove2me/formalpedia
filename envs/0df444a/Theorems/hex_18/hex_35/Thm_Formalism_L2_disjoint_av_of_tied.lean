-- Prove2me | Theorems.hex_18.hex_35.Thm_Formalism_L2_disjoint_av_of_tied
-- name    : Formalism.L2.disjoint_av_of_tied
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T09:42:19.083895+00:00
-- url     : https://prove2.me/theorems/1835fd56-77ab-51ff-bb91-b939ae4ae432
-- title:
--   L2: disjoint av of tied
-- statement:
--   The L2 construction uses the disjoint av of tied property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/Choice.lean#L270-L279
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/Choice.lean#L270-L279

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
open Classical

theorem Formalism.L2.disjoint_av_of_tied (hT : NChoiceTied D C I Av) (hconds : Formalism.MainNotions.IntegralHeckeEveryConjugate D (BlochKatoReduction.bk0 D) I.E I.N0)
    (w : D.what₂.places.Pl) (hw : TwistedAt D w) (hW1 : D.ntw.NonzeroIndexPlace (C.twI w))
    (hset : BlochKatoReduction.Gen.SetHyp (BlochKatoReduction.bk0 D) (C.twI w)) (hI : I.Ok (C.twI w)) :
    Disjoint (C.Q w) (avD D Av (C.twI w)) := by sorry
