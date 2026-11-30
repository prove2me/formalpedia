-- Prove2me | Theorems.hex_47.hex_26.Thm_LateralTheory_KummerTheory_AdicAlg_of
-- name    : LateralTheory.KummerTheory.AdicAlg_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:27:58.65614+00:00
-- url     : https://prove2.me/theorems/47263108-c9f2-5e84-b782-5275d5202197
-- title:
--   Kummer Theory: Adic Alg of
-- statement:
--   The Kummer Theory construction uses the Adic Alg of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/AdicAlgPf.lean#L73-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/AdicAlgPf.lean#L73-L112

import Definitions.hex_8d.hex_fc.Def_Development_EtaleCohomology_KummerTheory_AdicDegPf
import Definitions.hex_44.hex_07.Def_Development_EtaleCohomology_KummerTheory_AdicAlgPf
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
open scoped TensorProduct
open LateralTheory LateralTheory.KummerTheory

theorem LateralTheory.KummerTheory.AdicAlg_of : AdicAlg := by sorry
