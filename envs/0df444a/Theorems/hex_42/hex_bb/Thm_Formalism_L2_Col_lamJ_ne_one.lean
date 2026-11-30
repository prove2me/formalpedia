-- Prove2me | Theorems.hex_42.hex_bb.Thm_Formalism_L2_Col_lamJ_ne_one
-- name    : Formalism.L2.Col.lamJ_ne_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-25T11:47:51.518714+00:00
-- url     : https://prove2.me/theorems/42bbb125-1f0a-5ed6-9def-c946a1e030a2
-- title:
--   Col: lam J ne one
-- statement:
--   The Col construction uses the lam J ne one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/LevGCount.lean#L400-L403
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/LevGCount.lean#L400-L403

import Mathlib
import Definitions.hex_b4.hex_4d.Def_Formalism_LocalToGlobal_Columns_GenericUnipotentCharacter
import Definitions.hex_e3.hex_ba.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_DimensionMassJointBound
import Definitions.hex_16.hex_90.Def_Formalism_LocalToGlobal_Columns_LevGCount
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset IsDedekindDomain NumberField
open Formalism Formalism.L2 Formalism.L2.Col
variable {n : ℕ} {κ : Type} [CommRing κ] {K : Type} [Field K]

theorem Formalism.L2.Col.lamJ_ne_one {ψ : AddChar κ K} (hψ : ψ ≠ 1) (χ : ℕ → κˣ →* Kˣ) {r : ℕ} (t j : ℕ) (hr : 2 ≤ r) (hn : r ≤ n) :
    lamJ ψ χ n r t j ≠ 1 := by sorry
