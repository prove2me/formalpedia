-- Prove2me | Theorems.hex_1f.hex_79.Thm_P2M_Formalism_MainNotions_G_ExtremalProjector_cn_NO_braid__1a01b8205924
-- name    : P2M_Formalism_MainNotions_G_ExtremalProjector_cn_NO_braid__1a01b8205924
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:03:06.540182+00:00
-- url     : https://prove2.me/theorems/1f79ce25-c577-5e7e-8d0d-c6f90874f450
-- title:
--   P2 M Formalism Main Notions G Extremal Projector cn NO braid  1a01b8205924: P2 M Formalism Main Notions G Extremal Projector cn NO braid  1a01b8205924
-- statement:
--   The P2 M Formalism Main Notions G Extremal Projector cn NO braid  1a01b8205924 construction uses the P2 M Formalism Main Notions G Extremal Projector cn NO braid  1a01b8205924 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TruncatedChains/CnNOOfNormal.lean#L128-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TruncatedChains/CnNOOfNormal.lean#L128-L154

import Definitions.hex_06.hex_82.Def_Formalism_SharpRestriction_GrowthBounds_TruncatedChains_CnStepsTail
import Definitions.hex_61.hex_a1.Def_Formalism_SharpRestriction_GrowthBounds_TruncatedChains_CnNOOfNormal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ExtremalProjector
open Formalism.MainNotions.G
variable {n : ℕ}

theorem P2M_Formalism_MainNotions_G_ExtremalProjector_cn_NO_braid__1a01b8205924 {j : ℕ} (l1 l2 : List (Fin n × Fin n)) (a b c : Fin n) (hab : a < b) (hbc : b < c)
    (h : NO n j (l1 ++ (b, c) :: (a, c) :: (a, b) :: l2)) :
    NO n j (l1 ++ (a, b) :: (a, c) :: (b, c) :: l2) := by sorry

alias «Formalism».«MainNotions».«G».«ExtremalProjector».«cn_NO_braid'» := P2M_Formalism_MainNotions_G_ExtremalProjector_cn_NO_braid__1a01b8205924
