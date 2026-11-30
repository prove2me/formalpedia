-- Prove2me | Theorems.hex_2c.hex_ea.Thm_LateralTheory_E_ResBijPf_smul_eq_of_cast
-- name    : LateralTheory.E.ResBijPf.smul_eq_of_cast
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:53:50.608611+00:00
-- url     : https://prove2.me/theorems/2cea54bb-93e4-563f-b799-de4bfd9d27d6
-- title:
--   Res Bij Pf: smul eq of cast
-- statement:
--   The Res Bij Pf construction uses the smul eq of cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ResBijPf.lean#L39-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ResBijPf.lean#L39-L40

import Definitions.hex_53.hex_44.Def_Development_EtaleCohomology_EtaleSheaves_HZeroPf
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_97.hex_f8.Def_Development_EtaleCohomology_EtaleSheaves_ResBijPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.ResBijPf
variable {q : ℕ} {i : ℤ}

theorem LateralTheory.E.ResBijPf.smul_eq_of_cast {U : Scheme.{0}} (G : Sec (tw q i) U) {a b : ℕ} (h : (a : ZMod q) = b) : a • G = b • G := by sorry
