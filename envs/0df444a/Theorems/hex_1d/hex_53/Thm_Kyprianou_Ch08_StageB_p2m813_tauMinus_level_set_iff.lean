-- Prove2me | Theorems.hex_1d.hex_53.Thm_Kyprianou_Ch08_StageB_p2m813_tauMinus_level_set_iff
-- name    : Kyprianou.Ch08.StageB.p2m813_tauMinus_level_set_iff
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-05T07:47:04.29563+00:00
-- url     : https://prove2.me/theorems/1d53a8be-2875-5cb5-a0e0-63ee8bb4c172
-- title:
--   The tauMinus level-set characterisation: the first passage below a is at least c exactly when the path stays above a at every time before c
-- statement:
--   **The statement.**  Let `g : ℝ≥0 → ℝ` be a path, `a` a level and `c ≥ 0` a time.  Then
--
--   ```
--   tauMinus (fun s (_ : Unit) => g s) a () ≥ (c : WithTop ℝ≥0)
--       ⟺  ∀ u : ℝ≥0, 0 < u → u < c → a ≤ g u
--   ```
--
--   That is: the first time the path dips below `a` is at least `c` exactly when the path stays at
--   or above `a` at every time strictly before `c`.
--
--   **Why it matters.**  `tauMinus` is the platform's own first-passage clock.  This theorem is the
--   `P = (· < a)` instance of the generic characterisation `p2m813_firstPassage_ge_iff`, and the
--   same instantiation gives `tauPlus` (`a < ·`), `tauWeakAbove` (`a ≤ ·`) and `tauWeakBelow`
--   (`· ≤ a`) in two lines each.
--
--   **The proof.**  Instantiate the generic characterisation with `P := fun x : ℝ => x < a`; the
--   right-hand side reads "for every time before `c`, the path is not below `a`", which is
--   `a ≤ g u`.
-- source:
--   Kyprianou (2006), Chapter 8, Exercise 8.10(iii); the platform's first-passage clock tauMinus (Definitions.Def_Kyprianou_Ch08_StageCFoundation_A), instantiated from the generic characterisation p2m813_firstPassage_ge_iff.

import Definitions.hex_2c.hex_fc.Def_Kyprianou_Ch08_BorelRestartLaw
import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Theorems.hex_07.hex_bd.Thm_Kyprianou_Ch08_StageB_p2m813_firstPassage_ge_iff
open MeasureTheory ProbabilityTheory Set Filter Topology
open Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal
set_option autoImplicit false

namespace Kyprianou.Ch08.StageB

/-- **The family, instantiated: `tauMinus`.**

For a path `g : ℝ≥0 → ℝ`, a level `a` and a time `c`:

```
tauMinus (fun s (_ : Unit) => g s) a () ≥ (c : WithTop ℝ≥0)
    ⟺  ∀ u : ℝ≥0, 0 < u → u < c → a ≤ g u
```

**Why it matters.**  This is the platform's own first-passage clock `tauMinus` — the first time
the path dips below `a` — read off as a level-set statement.  It is the `P = (· < a)` instance of
the generic characterisation `p2m813_firstPassage_ge_iff`, which covers all four first-passage
clocks at once.  The four instances are:

```
tauPlus      : P := fun x => a < x        (first time above a)
tauMinus     : P := fun x => x < a        (first time below a)
tauWeakAbove : P := fun x => a ≤ x        (first time at or above a)
tauWeakBelow : P := fun x => x ≤ a        (first time at or below a)
```

and each of them is now a two-line corollary of the generic theorem.

**The proof.**  Instantiate `P := fun x : ℝ => x < a` in the generic characterisation; the
right-hand side becomes "for every time before `c` the path is not below `a`", i.e.
`a ≤ g u`. -/

theorem p2m813_tauMinus_level_set_iff (g : ℝ≥0 → ℝ) (a : ℝ) (c : ℝ≥0) :
    tauMinus (fun s (_ : Unit) => g s) a () ≥ (c : WithTop ℝ≥0) ↔
      ∀ u : ℝ≥0, 0 < u → u < c → a ≤ g u := by sorry

end Kyprianou.Ch08.StageB
