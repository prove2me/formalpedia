-- Prove2me | Theorems.hex_48.hex_29.Thm_Kyprianou_Ch08_StageB_p2m810c_last_exit_level_set_closed
-- name    : Kyprianou.Ch08.StageB.p2m810c_last_exit_level_set_closed
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-01T21:55:40.505593+00:00
-- url     : https://prove2.me/theorems/48299aa1-4fed-5a7b-8112-4e95137e2558
-- title:
--   The sublevel sets of the last-exit time are closed in the path space
-- statement:
--   **The sublevel sets of the last-exit time are closed in the path space.**
--
--   Let `g : ℝ≥0 → ℝ` be a path, `L g = lastNegativeVisit (fun s _ => g s) ()` its last negative visit
--   time, and fix `c ≥ 0`.  Then
--
--   $$L\, g \le c \quad\Longleftrightarrow\quad orall u > c,\; 0 \le g\, u,$$
--
--   so
--
--   $$\{g \mid L\, g \le c\} \;=\; igcap_{u > c} \{g \mid 0 \le g\, u\},$$
--
--   an arbitrary intersection of closed sets, because `g ↦ g u` is continuous and `Ici 0` is closed.
--   Therefore the sublevel set of the last-exit time is closed for the topology of pointwise
--   convergence on `ℝ≥0 → ℝ`, and the last-exit time is upper semi-continuous; combined with
--   `borel_eq_generateFrom_Iic` this yields the Borel measurability published as
--   `p2m810b_last_exit_time_borel_measurable`.
-- source:
--   Kyprianou (2006), Chapter 8, Exercise 8.10(iii); reusable capability extracted from the round-11 proof of p2m810_last_exit_functional_borel_measurable (theorem a14ee321-9821-5e56-879e-6a2ec935bbda).

import Definitions.hex_2c.hex_fc.Def_Kyprianou_Ch08_BorelRestartLaw
open MeasureTheory ProbabilityTheory Set Filter Topology
open Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal
set_option autoImplicit false

namespace Kyprianou.Ch08.StageB

/-- **The sublevel sets of the last-exit time are closed in the path space.**

For every `c ≥ 0` the set

```
{g : ℝ≥0 → ℝ | lastNegativeVisit (fun s _ => g s) () ≤ c}
```

is closed for the topology of pointwise convergence (the product topology) on the path space.

This is the topological core of the round-11 target `p2m810_last_exit_functional_borel_measurable`
(theorem `a14ee321-9821-5e56-879e-6a2ec935bbda`), and it is reusable: any functional built from
the last-exit time by a Borel measurable operation inherits Borel measurability.

**The proof.**  `lastNegativeVisit g ≤ c` iff `0 ≤ g u` for every `u > c`, so the sublevel set
is `⋂ {u | c < u} {g | 0 ≤ g u}`; each `{g | 0 ≤ g u}` is the preimage of the closed ray
`Ici 0` under the continuous evaluation `g ↦ g u`, and an arbitrary intersection of closed sets
is closed. -/
theorem p2m810c_last_exit_level_set_closed (c : ℝ≥0) :
    IsClosed {g : ℝ≥0 → ℝ | lastNegativeVisit (fun s (_ : Unit) => g s) () ≤ (c : WithTop ℝ≥0)} := by
  sorry

end Kyprianou.Ch08.StageB
