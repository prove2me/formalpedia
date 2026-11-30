-- Prove2me | Theorems.hex_1e.hex_15.Thm_LateralTheory_KummerTheory_RedExPf_nsmul_congr
-- name    : LateralTheory.KummerTheory.RedExPf.nsmul_congr
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:35:04.046599+00:00
-- url     : https://prove2.me/theorems/1e151753-c20d-479a-a61a-fde012da46b6
-- title:
--   Red Ex Pf: nsmul congr
-- statement:
--   The Red Ex Pf construction uses the nsmul congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/RedExPf.lean#L9-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/RedExPf.lean#L9-L13

import Definitions.hex_2b.hex_b2.Def_Development_EtaleCohomology_KummerTheory_BockCut
import Definitions.hex_1c.hex_30.Def_Development_EtaleCohomology_KummerTheory_RedExPf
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
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.RedExPf
open LateralTheory.KummerTheory.BockCut

theorem LateralTheory.KummerTheory.RedExPf.nsmul_congr {q : ℕ} {i : ℤ} {U : Scheme.{0}} (y : Sec (tw q i) U) {n m : ℕ}
    (h : (n : ZMod q) = (m : ZMod q)) : n • y = m • y := by sorry
