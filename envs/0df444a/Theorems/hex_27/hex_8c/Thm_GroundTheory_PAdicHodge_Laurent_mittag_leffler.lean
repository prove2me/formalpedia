-- Prove2me | Theorems.hex_27.hex_8c.Thm_GroundTheory_PAdicHodge_Laurent_mittag_leffler
-- name    : GroundTheory.PAdicHodge.Laurent.mittag_leffler
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T01:49:03.214201+00:00
-- url     : https://prove2.me/theorems/278c4df2-66e0-57a2-9ee6-a7319b708aef
-- title:
--   Laurent: mittag leffler
-- statement:
--   The Laurent construction uses the mittag leffler property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/RobbaMittagLeffler.lean#L133-L354
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/RobbaMittagLeffler.lean#L133-L354

import Mathlib
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
import Definitions.hex_41.hex_ba.Def_GroundTheory_PAdicHodge_HighIndexSingleZeroOne
import Definitions.hex_8e.hex_bb.Def_GroundTheory_PAdicHodge_RobbaBounded
import Definitions.hex_41.hex_d4.Def_GroundTheory_PAdicHodge_RobbaNewton
import Definitions.hex_94.hex_78.Def_GroundTheory_PAdicHodge_RobbaClosed
import Definitions.hex_b7.hex_1a.Def_GroundTheory_PAdicHodge_RobbaMittagLeffler
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open Filter Topology Laurent
set_option linter.unusedSectionVars false
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
open GroundTheory.PAdicHodge.Laurent
variable {r : ℝ} {s : ℕ → ℝ} {f g : ℤ → K}

theorem GroundTheory.PAdicHodge.Laurent.mittag_leffler (hr : 0 < r) (hs0 : r ≤ s 0) (hmono : Monotone s) (hs1 : ∀ k, s k < 1)
    (hlim : ∀ ρ < 1, ∃ k, ρ ≤ s k)
    (hf : ∀ ρ, r ≤ ρ → ρ < 1 → ConvergesAt f ρ) (hg : ∀ ρ, r ≤ ρ → ρ < 1 → ConvergesAt g ρ)
    (hloc : ∀ k, ∃ a b : ℤ → K, (∀ ρ, r ≤ ρ → ρ ≤ s k → ConvergesAt a ρ ∧ ConvergesAt b ρ) ∧
      cmul a f + cmul b g = Pi.single 0 1) :
    ∃ a b : ℤ → K, (∀ ρ, r ≤ ρ → ρ < 1 → ConvergesAt a ρ ∧ ConvergesAt b ρ) ∧
      cmul a f + cmul b g = Pi.single 0 1 := by sorry
