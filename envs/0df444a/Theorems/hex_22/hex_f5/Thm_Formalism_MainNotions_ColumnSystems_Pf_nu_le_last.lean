-- Prove2me | Theorems.hex_22.hex_f5.Thm_Formalism_MainNotions_ColumnSystems_Pf_nu_le_last
-- name    : Formalism.MainNotions.ColumnSystems.Pf.nu_le_last
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T22:11:27.051365+00:00
-- url     : https://prove2.me/theorems/22f521b3-93d5-50b0-bd98-8c89fd6c9c7a
-- title:
--   Pf: nu le last
-- statement:
--   The Pf construction uses the nu le last property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/CoarseThresholdRatioConsecutive.lean#L30-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/CoarseThresholdRatioConsecutive.lean#L30-L42

import Definitions.hex_ae.hex_db.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CoarseDegreesLargeOfStd
import Definitions.hex_5a.hex_79.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CoarseThresholdRatioConsecutive
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G
variable {s r A : ℕ} {Ai Ci : Fin s → ℕ} {mu : Fin (2 * s + 1 + 1) → Fin (r + 1) → ℤ} {lam : Fin r → ℤ}

theorem Formalism.MainNotions.ColumnSystems.Pf.nu_le_last (hP : IsPair A Ai Ci mu lam) (hr : s ≤ r) (i : ℕ) (hi : i < s) :
    pairN (s := s) lam i ≤ -wbK mu (2 * i + 3) (r - 1) := by sorry
