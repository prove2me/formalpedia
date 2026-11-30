-- Prove2me | Theorems.hex_37.hex_04.Thm_PositivityTheory_HtPt_Mj_slice_mem
-- name    : PositivityTheory.HtPt.Mj.slice_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T11:29:24.919393+00:00
-- url     : https://prove2.me/theorems/3704ff5b-17f6-5927-8dfe-dafb084b4a6d
-- title:
--   Mj: slice mem
-- statement:
--   The Mj construction uses the slice mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/MjBase.lean#L43-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/MjBase.lean#L43-L50

import Mathlib
import Definitions.hex_cc.hex_39.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TranslateMemIndOrder
import Definitions.hex_ce.hex_26.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_DualOrder
import Definitions.hex_00.hex_09.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_TwhopfInd
import Definitions.hex_a3.hex_60.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_MjBase
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.BT TensorProduct
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Mj
variable {R : Type} [CommRing R]
variable {X Y Z : Type}

theorem PositivityTheory.HtPt.Mj.slice_mem {A : Subalgebra R (X → R)} {B : Subalgebra R (Y → R)} {g : X × Y → R}
    (hg : g ∈ pspan A B) (y : Y) : (fun x => g (x, y)) ∈ A := by sorry
