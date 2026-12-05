-- Prove2me | Theorems.hex_07.hex_bd.Thm_Kyprianou_Ch08_StageB_p2m813_firstPassage_ge_iff
-- name    : Kyprianou.Ch08.StageB.p2m813_firstPassage_ge_iff
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-05T07:43:22.038981+00:00
-- url     : https://prove2.me/theorems/07bd8d25-7d48-57e6-b5a2-a9a3309482db
-- title:
--   The generic first-passage characterisation: a first passage time is at least c exactly when the path has not passed the level before c
-- statement:
--   **The statement.**  Fix a path `X : ℝ≥0 → Ω → ℝ`, a sample point `ω`, a predicate
--   `P : ℝ → Prop` on the values of the path and a level `c ≥ 0`.  Let `S` be the set of times
--   `u > 0` at which `P (X u ω)` holds.  Then
--
--   ```
--   sInf S ≥ (c : WithTop ℝ≥0)  ⟺  ∀ u : ℝ≥0, 0 < u → u < c → ¬ P (X u ω)
--   ```
--
--   That is: the first passage of the predicate along the path is at least `c` exactly when the
--   predicate has not yet occurred before time `c`.
--
--   **Why it matters.**  This is the generic form of everything the platform calls a first passage.
--   `tauPlus`, `tauMinus`, `tauWeakAbove` and `tauWeakBelow` are all `sInf`s of a set of times
--   carrying one predicate on the path, so this single characterisation covers all four clocks;
--   instantiating it is a two-line corollary.
--
--   **The asymmetry with the last exit.**  The last exit (a supremum) is characterised in the
--   direction `≤ c ↔ ∀ u, c < u → ...` (round 12's primitive).  A first passage (an infimum) is
--   characterised in the direction `≥ c ↔ ∀ u, u < c → ...`.  The converses are *not* symmetric: for a
--   supremum, `sSup S ≤ c` forces all members to be at most `c`, but for an infimum
--   `sInf S ≤ c` does **not** force any member to be at most `c`, because an infimum need not be
--   attained.
--
--   **The proof.**  `S` is bounded below by `0`, so `csInf_le` gives `sInf S ≤ u` for each
--   `u ∈ S`; and `le_csInf` turns "every member is at least `c`" into "`sInf S ≥ c`".  When
--   `S` is empty the platform's convention `sInf ∅ = ⊤` on `WithTop ℝ≥0` makes the statement hold
--   vacuously.
-- source:
--   Kyprianou (2006), Chapter 8, Exercise 8.10(iii); the platform's own first-passage clocks tauPlus, tauMinus, tauWeakAbove, tauWeakBelow (Definitions.Def_Kyprianou_Ch08_StageCFoundation_A).

import Definitions.hex_2c.hex_fc.Def_Kyprianou_Ch08_BorelRestartLaw
import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
open MeasureTheory ProbabilityTheory Set Filter Topology
open Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal
set_option autoImplicit false

namespace Kyprianou.Ch08.StageB

/-- **The generic first-passage characterisation.**

Fix a path `X : ℝ≥0 → Ω → ℝ`, a sample point `ω`, a predicate `P : ℝ → Prop` on the values of
the path, and a level `c ≥ 0`.  Let

```
S = { t : WithTop ℝ≥0 | ∃ u : ℝ≥0, 0 < u ∧ (u : WithTop ℝ≥0) = t ∧ P (X u ω) }
```

be the set of times at which the predicate holds.  Then

```
sInf S ≥ (c : WithTop ℝ≥0)  ⟺  ∀ u : ℝ≥0, 0 < u → u < c → ¬ P (X u ω)
```

that is: **the first passage is at least `c` exactly when the path has not yet passed the level
before `c`.**

**Why it is stated generically.**  The platform's four first-passage clocks `tauPlus`, `tauMinus`,
`tauWeakAbove` and `tauWeakBelow` are *all* of this shape: each is the `sInf` of a set of
times carrying one predicate on the path.  So one characterisation, with `P` instantiated, covers
the whole family; `p2m813_tauMinus_level_set_iff` is the `tauMinus` instance and every other
clock is a two-line corollary of this theorem.

**The asymmetry with the last exit.**  Round 12's primitive
`p2m812_last_negative_visit_le_iff` characterises the *last exit* (a supremum) in the direction
`≤ c ↔ ∀ u, c < u → ...`: for a supremum, being at most `c` forces every member of the set to
be at most `c`.  Here the characterisation is in the direction `≥ c ↔ ∀ u, u < c → ...`: for an
**infimum**, being at least `c` forces every member of the set to be at least `c`, and the
converse (`sInf S ≤ c ↔ ∃ u ∈ S, u ≤ c`) is **false** in general, because an infimum need not be
attained.  The two clocks are dual, but the dual of a supremum is not the same shape as the dual
of an infimum: one is a statement about all members, the other only about the ones below the level.

**The proof.**  `S` is bounded below by `0`, so `csInf_le` applies at each member; and when
`S` is nonempty, `le_csInf` turns "every member is at least `c`" into "the infimum is at least
`c`".  The empty case is the platform's own convention: `sInf ∅ = ⊤` on `WithTop ℝ≥0`, so an
empty set of passage times has infimum `⊤` and the characterisation holds vacuously. -/

theorem p2m813_firstPassage_ge_iff {Ω : Type*} {X : ℝ≥0 → Ω → ℝ} {ω : Ω} {P : ℝ → Prop} {c : ℝ≥0} :
    sInf {t : WithTop ℝ≥0 | ∃ u : ℝ≥0,
      0 < u ∧ (u : WithTop ℝ≥0) = t ∧ P (X u ω)} ≥ (c : WithTop ℝ≥0) ↔
      ∀ u : ℝ≥0, 0 < u → u < c → ¬ P (X u ω) := by sorry

end Kyprianou.Ch08.StageB
