-- Prove2me | Theorems.hex_0e.hex_f5.Thm_UpperTheory_Host_le_floor_ez
-- name    : UpperTheory.Host.le_floor_ez
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T00:43:51.539114+00:00
-- url     : https://prove2.me/theorems/0ef53afd-d153-5563-b65f-aa50be298cd4
-- title:
--   Host: le floor ez
-- statement:
--   The Host construction uses the le floor ez property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/PrimeDiscriminants/SplitLow.lean#L8-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/PrimeDiscriminants/SplitLow.lean#L8-L16

import Mathlib
import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_49.hex_5e.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_SplitLow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory UpperTheory.Host
open Formalism.BasicNotions

theorem UpperTheory.Host.le_floor_ez (s : Scale) {c : ℝ} (hc : 0 < c) (hce : c ≤ s.ez) (B : ℕ) (hx : (B : ℝ) ^ (5 / c) ≤ s.x) :
    B ≤ ⌊s.x ^ (s.ez / 5)⌋₊ := by sorry
