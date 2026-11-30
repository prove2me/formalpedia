-- Prove2me | Theorems.hex_31.hex_01.Thm_LateralTheory_KummerTheory_IndPf_iSup_fin_succ_eq
-- name    : LateralTheory.KummerTheory.IndPf.iSup_fin_succ_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:26:25.943474+00:00
-- url     : https://prove2.me/theorems/3101b330-92ee-5ee1-b903-52c14a13d58a
-- title:
--   Ind Pf: i Sup fin succ eq
-- statement:
--   The Ind Pf construction uses the i Sup fin succ eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/ISupFinSuccEq.lean#L21-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/ISupFinSuccEq.lean#L21-L28

import Definitions.hex_05.hex_4e.Def_Development_EtaleCohomology_KummerTheory_ContCut
import Definitions.hex_55.hex_f3.Def_Development_EtaleCohomology_KummerTheory_ISupFinSuccEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.IndPf
open LateralTheory.KummerTheory.ContCut

theorem LateralTheory.KummerTheory.IndPf.iSup_fin_succ_eq {Y : Scheme.{0}} {n : ℕ} (V : Fin (n + 1) → Y.Opens) :
    (⨆ i, V i) = (⨆ i : Fin n, V i.castSucc) ⊔ V (Fin.last n) := by sorry
