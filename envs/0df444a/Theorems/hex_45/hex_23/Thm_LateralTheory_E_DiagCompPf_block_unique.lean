-- Prove2me | Theorems.hex_45.hex_23.Thm_LateralTheory_E_DiagCompPf_block_unique
-- name    : LateralTheory.E.DiagCompPf.block_unique
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:00:48.957055+00:00
-- url     : https://prove2.me/theorems/4523170f-d794-5265-ba5a-9d3aaa59f6ad
-- title:
--   Diag Comp Pf: block unique
-- statement:
--   The Diag Comp Pf construction uses the block unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/DiagCompPf.lean#L8-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/DiagCompPf.lean#L8-L17

import Definitions.hex_42.hex_58.Def_Development_EtaleCohomology_EtaleSheaves_PartDiagCut
import Definitions.hex_26.hex_7d.Def_Development_EtaleCohomology_EtaleSheaves_DiagCompPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LateralTheory.E.PartDiagCut
open LateralTheory LateralTheory.E LateralTheory.E.DiagCompPf

theorem LateralTheory.E.DiagCompPf.block_unique {A : Type} [CommRing A] (P R : PartDiagCut.Part A) (e : A) (he : e ∈ R.1) (a b : P.1)
    (ha : e * a.1 = e) (hb : e * b.1 = e) : a = b := by sorry
