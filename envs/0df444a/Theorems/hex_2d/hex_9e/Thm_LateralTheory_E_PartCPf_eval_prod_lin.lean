-- Prove2me | Theorems.hex_2d.hex_9e.Thm_LateralTheory_E_PartCPf_eval_prod_lin
-- name    : LateralTheory.E.PartCPf.eval_prod_lin
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:00:45.390385+00:00
-- url     : https://prove2.me/theorems/2d9e3ae5-ba02-417f-ba00-c2615ab3d92a
-- title:
--   Part CPf: eval prod lin
-- statement:
--   The Part CPf construction uses the eval prod lin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/PartCPf.lean#L27-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/PartCPf.lean#L27-L29

import Definitions.hex_42.hex_58.Def_Development_EtaleCohomology_EtaleSheaves_PartDiagCut
import Definitions.hex_5b.hex_25.Def_Development_EtaleCohomology_EtaleSheaves_PartCPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial LateralTheory.E.PartDiagCut GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.PartCPf

theorem LateralTheory.E.PartCPf.eval_prod_lin {R : Type} [CommRing R] (n : ℕ) (r : Fin n → R) (x : R) :
    (∏ l, (X - C (r l))).eval x = ∏ l, (x - r l) := by sorry
