-- Prove2me | Theorems.hex_39.hex_d3.Thm_Formalism_MainNotions_ColumnSystems_Pf_pf_X
-- name    : Formalism.MainNotions.ColumnSystems.Pf.pf_X
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T21:11:46.203221+00:00
-- url     : https://prove2.me/theorems/39d34196-8550-51d6-ae77-cc37a1518019
-- title:
--   Pf: pf X
-- statement:
--   The Pf construction uses the pf X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/PairFacts.lean#L176-L190
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/PairFacts.lean#L176-L190

import Definitions.hex_c8.hex_1c.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CoarseDegreeRatioConsecutive
import Definitions.hex_c7.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_PairCount
import Definitions.hex_fe.hex_78.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_UpperCountOfTopRows
import Definitions.hex_35.hex_72.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_PairFacts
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
open Formalism.MainNotions.G Finset
variable {s r : ℕ} {A : ℕ} {Ai Ci : Fin s → ℕ} {mu : Fin (2 * s + 1 + 1) → Fin (r + 1) → ℤ} {lam : Fin r → ℤ}

theorem Formalism.MainNotions.ColumnSystems.Pf.pf_X (h : IsPair A Ai Ci mu lam) (hr : s + 1 ≤ r) (La : ℝ)
    (hK : ∀ i : Fin s, (Ci i : ℝ) * (1 - La / ((r : ℝ) + 1)) ≤ ((pairN (s := s) lam i : ℤ) : ℝ)) :
    ((pairD mu lam : ℤ) : ℝ) ≤ ((pairC mu s : ℤ) : ℝ) + La / ((r : ℝ) + 1) * ∑ i, (Ci i : ℝ) := by sorry
