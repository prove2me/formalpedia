-- Prove2me | Theorems.hex_2d.hex_93.Thm_Formalism_L2_disjoint_design_of_tied
-- name    : Formalism.L2.disjoint_design_of_tied
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T09:42:24.348619+00:00
-- url     : https://prove2.me/theorems/2d93b010-10a2-585c-b9eb-090843df68f5
-- title:
--   L2: disjoint design of tied
-- statement:
--   The L2 construction uses the disjoint design of tied property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/Choice.lean#L294-L301
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/Choice.lean#L294-L301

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

theorem Formalism.L2.disjoint_design_of_tied (hT : NChoiceTied D C I (avDesign D)) (hconds : Formalism.MainNotions.IntegralHeckeEveryConjugate D (BlochKatoReduction.bk0 D) I.E I.N0)
    (w : D.what₂.places.Pl) (hw : TwistedAt D w) (hW1 : D.ntw.NonzeroIndexPlace (C.twI w))
    (hset : BlochKatoReduction.Gen.SetHyp (BlochKatoReduction.bk0 D) (C.twI w)) (hI : I.Ok (C.twI w)) :
    ∀ v ∈ C.Q w, ∀ p ∈ avPrimesDesign D (C.twI w), v ∉ placesOver D.host.E p := by sorry
