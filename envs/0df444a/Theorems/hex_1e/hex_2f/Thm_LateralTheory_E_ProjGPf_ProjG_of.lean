-- Prove2me | Theorems.hex_1e.hex_2f.Thm_LateralTheory_E_ProjGPf_ProjG_of
-- name    : LateralTheory.E.ProjGPf.ProjG_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:31:28.81889+00:00
-- url     : https://prove2.me/theorems/1e2f07df-147f-5cf1-b4fd-7e441b89bdf0
-- title:
--   Proj GPf: Proj G of
-- statement:
--   The Proj GPf construction uses the Proj G of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ProjGPf.lean#L63-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ProjGPf.lean#L63-L110

import Definitions.hex_ba.hex_34.Def_Development_EtaleCohomology_EtaleSheaves_TorEtPf
import Definitions.hex_d2.hex_3a.Def_Development_EtaleCohomology_EtaleSheaves_ProjGPf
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
open LateralTheory LateralTheory.E LateralTheory.E.ProjGPf
variable {S : Type} [CommRing S]

theorem LateralTheory.E.ProjGPf.ProjG_of : ProjG := by sorry
