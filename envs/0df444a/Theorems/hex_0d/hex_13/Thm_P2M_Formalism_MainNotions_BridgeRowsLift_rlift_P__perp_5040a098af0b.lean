-- Prove2me | Theorems.hex_0d.hex_13.Thm_P2M_Formalism_MainNotions_BridgeRowsLift_rlift_P__perp_5040a098af0b
-- name    : P2M_Formalism_MainNotions_BridgeRowsLift_rlift_P__perp_5040a098af0b
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T12:58:31.079566+00:00
-- url     : https://prove2.me/theorems/0d13ee2b-1f18-5e77-883b-4420df2380de
-- title:
--   P2 M Formalism Main Notions Bridge Rows Lift rlift P  perp 5040a098af0b: P2 M Formalism Main Notions Bridge Rows Lift rlift P  perp 5040a098af0b
-- statement:
--   The P2 M Formalism Main Notions Bridge Rows Lift rlift P  perp 5040a098af0b construction uses the P2 M Formalism Main Notions Bridge Rows Lift rlift P  perp 5040a098af0b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BridgeRowsLift.lean#L111-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BridgeRowsLift.lean#L111-L114

import Definitions.hex_d9.hex_9c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_LisoSmulMem
import Definitions.hex_7c.hex_72.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_LadjFrame
import Definitions.hex_31.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_LretrCancel
import Definitions.hex_97.hex_26.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_LTheta
import Definitions.hex_4d.hex_a5.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeRowsLift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeRowsLift
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat NumberField Module Formalism.MainNotions.BridgeLemma
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E}
variable {Λ : Submodule (𝓞 E) S.V} {X : Submodule E S.V} {P P' : S.V →ₗ[E] S.V}

theorem P2M_Formalism_MainNotions_BridgeRowsLift_rlift_P__perp_5040a098af0b (h : rlift_Spl Λ X P P') {y : S.V} (hy : ∀ x ∈ X, S.hT x y = 0) : P' y = 0 := by sorry

alias «Formalism».«MainNotions».«BridgeRowsLift».«rlift_P'_perp» := P2M_Formalism_MainNotions_BridgeRowsLift_rlift_P__perp_5040a098af0b
