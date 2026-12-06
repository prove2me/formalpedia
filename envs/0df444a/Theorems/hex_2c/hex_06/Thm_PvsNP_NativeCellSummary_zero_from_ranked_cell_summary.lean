-- Prove2me | Theorems.hex_2c.hex_06.Thm_PvsNP_NativeCellSummary_zero_from_ranked_cell_summary
-- name    : PvsNP.NativeCellSummary.zero_from_ranked_cell_summary
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-06T06:01:29.874556+00:00
-- url     : https://prove2.me/theorems/2c06ed26-5ef3-5620-a5f3-5d537224845f
-- title:
--   Address-indexed tape summaries can certify bounded native zero emission
-- statement:
--   Fix a native multitape machine, an explicit input, and a deadline $T$. An abstract state carries the control and head positions and a summary whose decoder can return a known blank, a known nonblank symbol, or an unknown value at any signed work-tape address. Each work tape has a declared finite alphabet that contains blank and every symbol written to that tape. Initially every claimed symbol is blank, the invariant holds, and the positive rank is at most $T$.
--
--   For every invariant abstract state and every admitted read tuple that is consistent with the summary at the old head positions, take the first matching native action. Require either that it emits zero or that the abstract successor stays invariant and its rank strictly decreases. In the continuation case challenge any fact claimed by the new summary. At a signed address other than the old head, the same fact must already follow from the old summary. At the old head, the fact must equal the actual write when present and the current read otherwise. The genuine blank-start native run then emits zero within $T$ ticks.
-- source:
--   Extension of the finite moving footprint result, https://prove2.me/theorems/49fc4db9-2e30-50a4-99c5-a1fef2897db1 .

import Definitions.hex_b2.hex_e8.Def_PvsNP_NativeCellSummary

set_option autoImplicit false

open Turing.MultiTapeTM.Universal PvsNP.WorkTapeAlphabet PvsNP.NativeCellSummary
open PvsNP.DescStackMicrosteps

theorem PvsNP.NativeCellSummary.zero_from_ranked_cell_summary (d : Desc) (x : List ℕ) (T : ℕ)
    (As : Alphabets) (width : As.length = d.tapes) (blanks : ∀ A ∈ As, none ∈ A)
    (allowed : ∀ row ∈ d.table, writesWithin As row.2.workTapes = true)
    {S : Type*} (start : S) (facts : S → Knowledge d)
    (next : Control d → S → List (Option ℕ) → S)
    (invariant : Control d → S → Prop) (rank : Control d → S → ℕ)
    (initial : invariant (project d (init d)) start)
    (startFacts : ∀ k p v, facts start k p = some v → v = none)
    (budget : rank (project d (init d)) start ≤ T)
    (positive : ∀ c s, invariant c s → 0 < rank c s)
    (progress : ∀ c s reads, invariant c s → admitted As reads = true →
      consistent c (facts s) reads →
      let a := selectAct d c.state (inputSymbol x c.input) reads
      let c' := advanceControl x c a
      let s' := next c s reads
      a.output = some 0 ∨
        (invariant c' s' ∧ rank c' s' < rank c s ∧ entails (available c (facts s) reads a) (facts s'))) :
    0 ∈ (simulate d x T).1 := by sorry
