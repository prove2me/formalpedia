-- Prove2me | Theorems.hex_19.hex_6a.Thm_LateralTheory_E_LZHensFinitePf_LZHensFinite_of_lift
-- name    : LateralTheory.E.LZHensFinitePf.LZHensFinite_of_lift
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:00:23.679552+00:00
-- url     : https://prove2.me/theorems/196a67b3-b3c1-5cef-9d01-b8693ceb8092
-- title:
--   LZHens Finite Pf: LZHens Finite of lift
-- statement:
--   The LZHens Finite Pf construction uses the LZHens Finite of lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LZHensFinitePf.lean#L49-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LZHensFinitePf.lean#L49-L81

import Definitions.hex_66.hex_5f.Def_Development_EtaleCohomology_EtaleSheaves_LZProperCut
import Definitions.hex_bd.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteMaximalSpectrumOfFiniteOfIsLocalRing
import Definitions.hex_fd.hex_d9.Def_Development_EtaleCohomology_EtaleSheaves_LZHensFinitePf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry
open LateralTheory LateralTheory.E LateralTheory.E.LZHensFinitePf

theorem LateralTheory.E.LZHensFinitePf.LZHensFinite_of_lift (hL : HensIdemLift) : LateralTheory.E.LZProperCut.LZHensFinite := by sorry
