-- Prove2me | Theorems.hex_3b.hex_b9.Thm_Formalism_MainNotions_DIV_CutDivD_pow_val_add
-- name    : Formalism.MainNotions.DIV.CutDivD.pow_val_add
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T12:29:46.988608+00:00
-- url     : https://prove2.me/theorems/3bb9dcbd-d1e6-4bb0-872f-7d44d3630bda
-- title:
--   Cut Div D: pow val add
-- statement:
--   The Cut Div D construction uses the pow val add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/ChainOperators/CutDivD.lean#L15-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/ChainOperators/CutDivD.lean#L15-L19

import Mathlib
import Definitions.hex_51.hex_44.Def_Formalism_SharpRestriction_Divisibility_ThetaNormsAndLinks
import Definitions.hex_22.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_CommutingEndomorphismPreservesInvariants
import Definitions.hex_ce.hex_3d.Def_Formalism_SharpRestriction_Divisibility_ChainOperators_ProjectorStatementOfIntegrality
import Definitions.hex_34.hex_2b.Def_Formalism_SharpRestriction_Divisibility_RankTruncation_LocalAdditiveCharacterExpansion
import Definitions.hex_69.hex_c7.Def_Formalism_SharpRestriction_Divisibility_ChainOperators_CutDivD
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.CutDivD
open Finset
open Finset

theorem Formalism.MainNotions.DIV.CutDivD.pow_val_add {R : Type} [CommRing R] {p : ℕ} [Fact p.Prime] {ζ : R}
    (hζ : IsPrimitiveRoot ζ p) (s t : ZMod p) :
    ζ ^ (s + t).val = ζ ^ s.val * ζ ^ t.val := by sorry
