-- Prove2me | Theorems.hex_2f.hex_bb.Thm_GlobalTheory_FlagInv_map_Xflag_eq
-- name    : GlobalTheory.FlagInv.map_Xflag_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T20:39:52.281133+00:00
-- url     : https://prove2.me/theorems/2fbb1454-9246-5871-8842-8425b1100d7e
-- title:
--   Flag Inv: map Xflag eq
-- statement:
--   The Flag Inv construction uses the map Xflag eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/InvUnitriangularMoveFrameMemFlagSubspace.lean#L38-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/InvUnitriangularMoveFrameMemFlagSubspace.lean#L38-L44

import Mathlib
import Definitions.hex_85.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsPrimitiveSub
import Definitions.hex_a8.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InvUnitriangularMoveFrameMemFlagSubspace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat IsDedekindDomain
open GlobalTheory GlobalTheory.FlagInv
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T : E}

theorem GlobalTheory.FlagInv.map_Xflag_eq (F : LFlag S r T) (a : S.V ≃ₗ[E] S.V)
    (h : ∀ b : Fin (r + 1), a (frame F b) - frame F b ∈ Xflag F b.val) (j : ℕ) :
    (Xflag F j).map (a : S.V →ₗ[E] S.V) = Xflag F j := by sorry
