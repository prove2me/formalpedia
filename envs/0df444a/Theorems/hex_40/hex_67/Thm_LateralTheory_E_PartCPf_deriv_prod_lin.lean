-- Prove2me | Theorems.hex_40.hex_67.Thm_LateralTheory_E_PartCPf_deriv_prod_lin
-- name    : LateralTheory.E.PartCPf.deriv_prod_lin
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:01:02.001973+00:00
-- url     : https://prove2.me/theorems/4067d03d-20f7-4e6b-ba49-f598697ac584
-- title:
--   Part CPf: deriv prod lin
-- statement:
--   The Part CPf construction uses the deriv prod lin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/PartCPf.lean#L31-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/PartCPf.lean#L31-L35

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

theorem LateralTheory.E.PartCPf.deriv_prod_lin {R : Type} [CommRing R] (n : ℕ) (r : Fin n → R) (x : R) :
    (derivative (∏ l, (X - C (r l)))).eval x = ∑ l, ∏ m ∈ Finset.univ.erase l, (x - r m) := by sorry
