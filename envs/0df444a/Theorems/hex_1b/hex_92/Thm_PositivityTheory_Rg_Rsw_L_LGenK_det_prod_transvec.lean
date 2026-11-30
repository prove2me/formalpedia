-- Prove2me | Theorems.hex_1b.hex_92.Thm_PositivityTheory_Rg_Rsw_L_LGenK_det_prod_transvec
-- name    : PositivityTheory.Rg.Rsw.L.LGenK.det_prod_transvec
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:53:44.355267+00:00
-- url     : https://prove2.me/theorems/1b926148-1579-4fe6-b01c-46f0d41d59ed
-- title:
--   LGen K: det prod transvec
-- statement:
--   The LGen K construction uses the det prod transvec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/RegularisedSiegelWeil/SingularNullSets/LGenKA.lean#L14-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/RegularisedSiegelWeil/SingularNullSets/LGenKA.lean#L14-L18

import Mathlib
import Definitions.hex_b2.hex_b2.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LGenKA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L PositivityTheory.Rg.Rsw.L.LGenK
open Matrix
variable {n : Type} [Fintype n] [DecidableEq n]

theorem PositivityTheory.Rg.Rsw.L.LGenK.det_prod_transvec {K : Type} [CommRing K] (L : List (TransvectionStruct n K)) :
    (L.map TransvectionStruct.toMatrix).prod.det = 1 := by sorry
