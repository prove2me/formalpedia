-- Prove2me | solution 1 for LangtonsAnt.crossing_backward_one
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:31:53.845249+00:00
-- url     : https://prove2.me/submissions/0beb1de1-2049-49cc-95a8-53eb05b6f5cf

import Definitions.hex_fe.hex_0b.Def_LangtonsAnt_Stretch
import Theorems.hex_95.hex_b5.Thm_LangtonsAnt_run_col_of_not_visited
import Theorems.hex_84.hex_86.Thm_LangtonsAnt_step_stretch

/-
Stretching (`proofs/langtons_ant/two_black_cells.md`, Section 3).

A *leveling* is a vector `u` together with a level function on the cells that the translation
by `u` raises by 4; for a highway with drift `u = (2 e₁, 2 e₂)` the level is `e₁ x + e₂ y`.
`stretch L s σ` moves everything on the levels `≥ s` (the cells and, if it is there, the ant)
by `u` and fills the gap with a copy of the four levels below the seam `s`.
`stretchN L s n` does this `n` times.

Formalized here:

* `step_stretch`, `run_stretchN_low`, `run_stretchN_high` : the step of the ant commutes with
  stretching as long as the ant neither crosses the seam nor stands on the four levels below
  it (Lemma 3.2);
* `stretchN_seam` : the seam can be moved through levels on which the coloring is periodic
  (Lemma 3.3);
* `crossing_forward`, `crossing_backward` : a block of 104 steps that moves the ant by `±u` and
  carries the coloring with it absorbs the inserted periods (Lemma 3.4);
* `stretchN_pos_low`, …, `stretchN_col_gap` : what `stretchN` does to a state, in closed form
  (Definition 3.1);
* `crossing_forward_pos`, `crossing_backward_pos` : where the ant stands during the inserted
  periods (the last sentences of Lemma 3.4);
* `insertion`, `insertion_highway_low`, `insertion_highway_high` : the Insertion Theorem
  (Theorem 3.6, parts 1 and 3), for a guard given as a derivation (`Guarded`);
* `insertion_visited`, `insertion_complete_low`, `insertion_complete_high` : the Insertion Theorem
  with the cells on which the ant of the stretched run stands (all three parts of Theorem 3.6),
  for a guard that carries this set of cells (`GuardedV`);
* `insertion2` : the induction for two stretches, with hypotheses on the state that carries the
  inner stretch (`Guarded2`);
* `insertion_perp`, `insertion_perp_highway` : two perpendicular stretches (Theorem 3.8), with
  hypotheses on the base run only (`GuardedPerp`);
* `insertion_par`, `insertion_par_highway` : two stretches along the same leveling
  (Theorem 3.8), with hypotheses on the base run only (`GuardedPar`);
* `insertion_visited_from` : the cells of the ant from a later time on, for a guard cut in two;
* `stretchN_black_iff`, `stretch2_black_iff` (with `fill_white_perp`, `fill_white_par`,
  `moveCell_perp`, `moveCell_par`) : if the fill periods are white, the stretched states are the
  states in which the black cells above the seams are moved, the members of a family (Section 4).

Nothing here depends on the rule of the ant beyond the definition of `step`, and nothing
depends on the number 104, which is written `P` below.
-/

namespace LangtonsAnt

/-! ### Levelings -/

/-! ### Runs -/

/-! ### Stretching by one period -/

theorem stretch_pos_low {L : Leveling} {s : Int} {σ : State} (h : L.lev σ.pos < s) :
    (stretch L s σ).pos = σ.pos := by
  show (if L.lev σ.pos < s then σ.pos else σ.pos + L.u) = σ.pos
  rw [if_pos h]

theorem stretch_pos_high {L : Leveling} {s : Int} {σ : State} (h : s ≤ L.lev σ.pos) :
    (stretch L s σ).pos = σ.pos + L.u := by
  show (if L.lev σ.pos < s then σ.pos else σ.pos + L.u) = σ.pos + L.u
  rw [if_neg (by omega)]

/-- Commutation along a run on the high side: the ant stays at or above the seam. -/
theorem run_stretch_high (L : Leveling) (s : Int) :
    ∀ (k : Nat) (σ : State), (∀ i, i ≤ k → s ≤ L.lev (run i σ).pos) →
      run k (stretch L s σ) = stretch L s (run k σ)
  | 0, _, _ => rfl
  | k + 1, σ, h => by
    have h0 : s ≤ L.lev σ.pos := h 0 (by omega)
    have h1 : s ≤ L.lev (step σ).pos := by
      have := h 1 (by omega)
      rw [run_one] at this
      exact this
    rw [run_succ, step_stretch L s σ (Or.inr ⟨h0, h1⟩), run_succ]
    exact run_stretch_high L s k (step σ) (fun i hi => h (i + 1) (by omega))

/-! ### Stretching by `n` periods -/

/-! ### What `stretchN` does, in closed form (Definition 3.1) -/

/-! ### Crossing -/

/-- A cell whose level is outside the levels of the block keeps its color. -/
theorem block_col_low {L : Leveling} {P : Nat} {σ : State} {s : Int}
    (lo : ∀ i, i < P → s + 4 ≤ L.lev (run i σ).pos) (z : Cell) (hz : L.lev z < s + 4) :
    (run P σ).col z = σ.col z := by
  apply run_col_of_not_visited
  intro i hi e
  have := lo i hi
  rw [e] at this
  omega

theorem block_col_high {L : Leveling} {P : Nat} {σ : State} {s' : Int}
    (hi : ∀ i, i < P → L.lev (run i σ).pos + 5 ≤ s') (z : Cell) (hz : s' - 4 ≤ L.lev z) :
    (run P σ).col z = σ.col z := by
  apply run_col_of_not_visited
  intro i hi' e
  have := hi i hi'
  rw [e] at this
  omega

/-! ### The Insertion Theorem -/

/-! ### Two stretches (Theorem 3.8)

The state is stretched by `n₂` periods along `L₂` (the inner stretch) and then by `n₁` periods
along `L₁` (the outer stretch). `Guarded2` is a guard for both, as a derivation; its rules speak
about the base state `τ` and about `stretchN L₂ b n₂ τ`, the state with the inner stretch applied.
The lemmas after the theorem show how these hypotheses follow from hypotheses on the base run,
for perpendicular stretches and for two stretches along the same leveling. -/

/-! ### The coloring of a stretched state, cell by cell -/

/-! ### Two perpendicular stretches -/

/-! ### Two stretches along the same leveling

The outer stretch is the lower one: its seam `a` stays at or below the seam `b` of the inner
stretch, so that the levels at and below `a` are not changed by the inner stretch. -/

/-! ### Theorem 3.8 with hypotheses on the base run only -/

/-! ### Certificates -/

/-! ### The Insertion Theorem with the visited cells (Theorem 3.6, all three parts) -/

/-! ### Two stretches: the highway (Theorem 3.8 (2)) -/

/-! ### The cells of the ant from a later time on -/

/-! ### The members of a family are the stretched states -/

end LangtonsAnt

open LangtonsAnt in
theorem solution {L : Leveling} {P : Nat} {σ : State} {s s' : Int} (hP : 0 < P)
    (h : CrossBackward L P σ s s') : run P (stretch L s σ) = stretch L s' σ := by
  have h0lo : s + 4 ≤ L.lev σ.pos := h.lo 0 hP
  have h0hi : L.lev σ.pos + 5 ≤ s' := h.hi 0 hP
  have hend : s ≤ L.lev (run P σ).pos := by rw [h.pos, L.lev_sub]; omega
  have hall : ∀ i, i ≤ P → s ≤ L.lev (run i σ).pos := by
    intro i hi
    by_cases e : i = P
    · rw [e]; exact hend
    · have := h.lo i (by omega); omega
  rw [run_stretch_high L s P σ hall]
  apply State.ext
  · funext y
    show (if L.lev y < s then (run P σ).col y else (run P σ).col (y - L.u))
        = (if L.lev y < s' then σ.col y else σ.col (y - L.u))
    by_cases h1 : L.lev y < s
    · rw [if_pos h1, if_pos (by omega), block_col_low h.lo y (by omega)]
    · by_cases h2 : L.lev y < s + 4
      · rw [if_neg h1, if_pos (by omega),
            block_col_low h.lo (y - L.u) (by rw [L.lev_sub]; omega)]
        exact (h.per y (by omega) h2).symm
      · by_cases h3 : L.lev y < s'
        · have hc := h.cov (y - L.u) (by rw [L.lev_sub]; omega) (by rw [L.lev_sub]; omega)
          rw [Cell.sub_add_cancel] at hc
          rw [if_neg h1, if_pos h3, hc]
        · rw [if_neg h1, if_neg h3, block_col_high h.hi (y - L.u) (by rw [L.lev_sub]; omega)]
  · rw [stretch_pos_high hend, stretch_pos_low (by omega), h.pos, Cell.sub_add_cancel]
  · show (run P σ).dir = σ.dir
    exact h.dir
