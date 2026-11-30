-- Prove2me | Theorems.hex_45.hex_69.Thm_LateralTheory_E_ProjFPf_projF
-- name    : LateralTheory.E.ProjFPf.projF
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:24:11.043757+00:00
-- url     : https://prove2.me/theorems/45694062-c715-52cf-8174-d295a5aec021
-- title:
--   Proj FPf: proj F
-- statement:
--   The Proj FPf construction uses the proj F property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ProjFPf.lean#L94-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ProjFPf.lean#L94-L156

import Definitions.hex_ba.hex_34.Def_Development_EtaleCohomology_EtaleSheaves_TorEtPf
import Definitions.hex_d4.hex_99.Def_Development_EtaleCohomology_EtaleSheaves_ProjFPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LateralTheory.E.t_E1Cut LateralTheory.E.LCSplitPf LateralTheory.E.TorEtPf
open LateralTheory LateralTheory.E LateralTheory.E.ProjFPf

theorem LateralTheory.E.ProjFPf.projF : ProjF := by sorry
