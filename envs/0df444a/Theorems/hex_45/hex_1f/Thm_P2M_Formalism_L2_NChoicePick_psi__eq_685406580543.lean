-- Prove2me | Theorems.hex_45.hex_1f.Thm_P2M_Formalism_L2_NChoicePick_psi__eq_685406580543
-- name    : P2M_Formalism_L2_NChoicePick_psi__eq_685406580543
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T09:59:21.823395+00:00
-- url     : https://prove2.me/theorems/451fa575-eae0-55c1-b7cf-afe6dab73d7b
-- title:
--   P2 M Formalism L2 NChoice Pick psi  eq 685406580543: P2 M Formalism L2 NChoice Pick psi  eq 685406580543
-- statement:
--   The P2 M Formalism L2 NChoice Pick psi  eq 685406580543 construction uses the P2 M Formalism L2 NChoice Pick psi  eq 685406580543 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/Choice.lean#L241-L246
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/Choice.lean#L241-L246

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

theorem P2M_Formalism_L2_NChoicePick_psi__eq_685406580543 (hT : NChoicePick D C I Av) (w : D.what₂.places.Pl) (hw : TwistedAt D w) :
    (⟨C.Q w, C.k' w, C.psi' w⟩ : TwPick D (C.twI w)) =
      ⟨(expPick D I (avD D Av (C.twI w)) (C.twI w)).1, (expPick D I (avD D Av (C.twI w)) (C.twI w)).2.1,
        BlochKatoReduction.Gen.psiAt (C.sd w) (expPick D I (avD D Av (C.twI w)) (C.twI w)).2.2⟩ := by sorry

alias «Formalism».«L2».«NChoicePick».«psi'_eq» := P2M_Formalism_L2_NChoicePick_psi__eq_685406580543
