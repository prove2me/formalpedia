-- Prove2me | solution 1 for LangtonsAnt.backward_stack
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:35:51.969993+00:00
-- url     : https://prove2.me/submissions/63b36d54-ec24-45df-9026-80ba6de3786e

import Definitions.hex_cb.hex_57.Def_LangtonsAnt_StretchMany
import Theorems.hex_f0.hex_77.Thm_LangtonsAnt_Safe_mono
import Theorems.hex_93.hex_45.Thm_LangtonsAnt_Side_safe
import Theorems.hex_59.hex_1a.Thm_LangtonsAnt_Side_through
import Theorems.hex_5e.hex_2a.Thm_LangtonsAnt_Stacked_left
import Theorems.hex_42.hex_31.Thm_LangtonsAnt_crossing_backward
import Theorems.hex_2b.hex_5f.Thm_LangtonsAnt_crossing_backward_pos
import Theorems.hex_11.hex_4c.Thm_LangtonsAnt_inserted_index
import Theorems.hex_26.hex_f2.Thm_LangtonsAnt_run_stack
import Theorems.hex_54.hex_44.Thm_LangtonsAnt_stack_dir
import Theorems.hex_7f.hex_6e.Thm_LangtonsAnt_stack_pos
import Theorems.hex_72.hex_58.Thm_LangtonsAnt_stretchN_col

/-
The Insertion Theorem for any number of stretches.

`Stretch.lean` proves the Insertion Theorem for one stretch and for two stretches that are
perpendicular or lie along the same leveling. Here the number of stretches is arbitrary, and two
of them may also have opposite directions.

A *layer* is a stretch: a leveling, a seam and a number of periods. A *stack* is a list of layers;
`stack As σ` applies them to the state `σ`, the last layer of the list first, so that the first
layer of the list is the outermost one.

The three mutual positions of two stretches (perpendicular, the same direction, opposite
directions) enter through one notion. A layer `A` is *transparent* for the levels `[lo, hi)` of a
leveling `L` (`Transp L lo hi A`) if, as far as these levels are concerned, the stretch `A` does
nothing: it keeps the `L`-levels of the cells there, commutes there with the translation by the
vector of `L`, and moves no cell across the two ends of the interval. A stack is `Stacked` if
every layer is transparent, on the four levels under the seam of every layer outside it.

Formalized here:

* `Transp.perp`, `Transp.above`, `Transp.below` : a layer is transparent for a perpendicular
  leveling on all levels, for its own leveling below its seam, and for the opposite leveling
  beyond its seam;
* `run_stack` : a run that crosses no seam commutes with a stacked stack (Lemma 3.2 for stacks);
* `seam_stack`, `CrossForward.through`, `CrossBackward.through` : the hypotheses of Lemmas 3.3 and 3.4
  for one layer survive the layers inside it;
* `GuardedL`, `insertionL` : a guard for a stack, with all hypotheses on the base run, and the
  Insertion Theorem: the run of the stretched state is the base run with the periods of every
  crossing inserted;
* `stack_agree`, `insertionL_pos`, `insertionL_highway` : if the guard ends in a state with a
  certificate of the Highway Lemma on a region that lies on one side of every seam, the stretched
  state is on the same highway, moved by the layers whose seams lie below the region;
* `stack_black_iff` : if the fill periods are white, the black cells of the stretched state are
  the black cells of the state, moved by the layers (the members of a family);
* `GuardedPerp.guardedL`, `GuardedPar.guardedL` : the guards of Theorem 3.8 are guards in the
  present sense, so that theorem is a special case.

As in `Stretch.lean`, nothing depends on the rule of the ant beyond `step`, or on the number 104.

A checker for these guards is in `CheckerMany.lean`, and families with three, four and five
stretches whose guards it has checked are in `FamiliesMany.lean`. The text that goes with this
file is Section 3.8 of `proofs/langtons_ant/two_black_cells.md`.
-/

namespace LangtonsAnt

/-! ### Layers and stacks -/

theorem Layer.app_col (A : Layer) (σ : State) (y : Cell) : (A.app σ).col y = σ.col (A.pl y) :=
  stretchN_col A.L A.s A.n σ y

theorem stack_col : ∀ (As : List Layer) (σ : State) (y : Cell), (stack As σ).col y = σ.col (pls As y)
  | [], _, _ => rfl
  | A :: As, σ, y => by
    show (A.app (stack As σ)).col y = σ.col (pls As (A.pl y))
    rw [A.app_col, stack_col As σ]

theorem All.imp₂ {p q r : Layer → Prop} (h : ∀ A, p A → q A → r A) :
    ∀ {As : List Layer}, All p As → All q As → All r As
  | [], _, _ => trivial
  | _ :: _, hp, hq => ⟨h _ hp.1 hq.1, All.imp₂ h hp.2 hq.2⟩

/-! ### Transparency -/

section Lists

variable {L : Leveling} {lo hi : Int}

theorem mvs_lev : ∀ {As : List Layer}, All (Transp L lo hi) As →
    ∀ p, lo ≤ L.lev p → L.lev p < hi → L.lev (mvs As p) = L.lev p
  | [], _, _, _, _ => rfl
  | A :: As, h, p, h1, h2 => by
    have ih := mvs_lev h.2 p h1 h2
    show L.lev (A.mv (mvs As p)) = L.lev p
    rw [h.1.mv_lev (mvs As p) (by omega) (by omega), ih]

theorem mvs_add : ∀ {As : List Layer}, All (Transp L lo hi) As →
    ∀ p, lo ≤ L.lev p → L.lev p + 4 < hi → mvs As (p + L.u) = mvs As p + L.u
  | [], _, _, _, _ => rfl
  | A :: As, h, p, h1, h2 => by
    have e := mvs_lev h.2 p h1 (by omega)
    show A.mv (mvs As (p + L.u)) = A.mv (mvs As p) + L.u
    rw [mvs_add h.2 p h1 h2]
    exact h.1.mv_add (mvs As p) (by omega) (by omega)

theorem pls_lev : ∀ {As : List Layer}, All (Transp L lo hi) As →
    ∀ z, lo ≤ L.lev z → L.lev z < hi → L.lev (pls As z) = L.lev z
  | [], _, _, _, _ => rfl
  | A :: As, h, z, h1, h2 => by
    have e := h.1.pl_lev z h1 h2
    show L.lev (pls As (A.pl z)) = L.lev z
    rw [pls_lev h.2 (A.pl z) (by omega) (by omega), e]

theorem pls_sub : ∀ {As : List Layer}, All (Transp L lo hi) As →
    ∀ z, lo + 4 ≤ L.lev z → L.lev z < hi → pls As (z - L.u) = pls As z - L.u
  | [], _, _, _, _ => rfl
  | A :: As, h, z, h1, h2 => by
    have e := h.1.pl_lev z (by omega) h2
    show pls As (A.pl (z - L.u)) = pls As (A.pl z) - L.u
    rw [h.1.pl_sub z h1 h2]
    exact pls_sub h.2 (A.pl z) (by omega) (by omega)

/-- The same with a plus sign. -/
theorem pls_add {As : List Layer} (h : All (Transp L lo hi) As) (z : Cell) (h1 : lo ≤ L.lev z)
    (h2 : L.lev z + 4 < hi) : pls As (z + L.u) = pls As z + L.u := by
  have e := pls_sub h (z + L.u) (by rw [L.lev_add]; omega) (by rw [L.lev_add]; omega)
  rw [Cell.add_sub_cancel] at e
  rw [e, Cell.sub_add_cancel]

end Lists

/-! ### Stacks that commute with the run -/

/-- The inner part of a stack is transparent for every layer of the outer part. -/
theorem Stacked.inner : ∀ {Bs Cs : List Layer}, Stacked (Bs ++ Cs) →
    All (fun B => All (Transp B.L (B.s - 4) B.s) Cs) Bs
  | [], _, _ => trivial
  | _ :: _, _, h => ⟨All.right h.1, Stacked.inner h.2⟩

/-! ### The rules of one layer, seen through the layers inside it -/

/-- **Lemma 3.4 (b) through a stack.** -/
theorem CrossBackward.through {L : Leveling} {P : Nat} (hP : 0 < P) {τ : State} {s s' : Int} {Cs : List Layer}
    (hc : CrossBackward L P τ s s') (ht : All (Transp L (s - 4) s') Cs)
    (hrun : ∀ i, i ≤ P → run i (stack Cs τ) = stack Cs (run i τ)) :
    CrossBackward L P (stack Cs τ) s s' := by
  have h0lo : s + 4 ≤ L.lev τ.pos := hc.lo 0 hP
  have h0hi : L.lev τ.pos + 5 ≤ s' := hc.hi 0 hP
  have hpos : ∀ i, i ≤ P → (run i (stack Cs τ)).pos = mvs Cs (run i τ).pos :=
    fun i hi => by rw [hrun i hi, stack_pos]
  have hlev : ∀ i, i < P → L.lev (mvs Cs (run i τ).pos) = L.lev (run i τ).pos := by
    intro i hi
    have h1 := hc.lo i hi
    have h2 := hc.hi i hi
    exact mvs_lev ht _ (by omega) (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have e := mvs_add ht (τ.pos - L.u) (by rw [L.lev_sub]; omega) (by rw [L.lev_sub]; omega)
    rw [Cell.sub_add_cancel] at e
    rw [hpos P (Nat.le_refl P), hc.pos, stack_pos, e, Cell.add_sub_cancel]
  · rw [hrun P (Nat.le_refl P), stack_dir, stack_dir]
    exact hc.dir
  · intro i hi
    rw [hpos i (by omega), hlev i hi]
    exact hc.lo i hi
  · intro i hi
    rw [hpos i (by omega), hlev i hi]
    exact hc.hi i hi
  · intro z h1 h2
    have e := pls_lev ht z (by omega) (by omega)
    rw [stack_col, stack_col, pls_sub ht z (by omega) (by omega)]
    exact hc.per (pls Cs z) (by omega) (by omega)
  · intro z h1 h2
    have e := pls_lev ht z (by omega) (by omega)
    rw [hrun P (Nat.le_refl P), stack_col, stack_col, pls_add ht z (by omega) (by omega)]
    exact hc.cov (pls Cs z) (by omega) (by omega)

/-! ### The outer layers during the inserted periods -/

/-- The cells of the ant during the periods inserted by a backward crossing. -/
theorem inserted_backward_pos {L : Leveling} {P : Nat} (hP : 0 < P) {X : State} {s s' : Int} (n : Nat)
    (hc : CrossBackward L P X s s') :
    ∀ k, k ≤ P * n → ∃ i j, i ≤ P ∧ (run k (stretchN L s n X)).pos = (run i X).pos + Cell.nsmul j L.u := by
  intro k hk
  by_cases hn : n = 0
  · subst hn
    have hk0 : k = 0 := by simpa using hk
    subst hk0
    exact ⟨0, 0, Nat.zero_le P, (Cell.add_nsmul_zero _ _).symm⟩
  · obtain ⟨j, i, hj, hi, e⟩ := inserted_index hP (by omega) hk
    exact ⟨i, n - j, hi, by rw [e, crossing_backward_pos hP n X s s' hc j i hj hi]⟩

/-! ### The guard and the Insertion Theorem -/

/-- The outer layers do not notice the periods that a crossing inserts. -/
theorem outer_safe {P : Nat} {τ : State} {Bs Cs : List Layer} {A : Layer} {J : Nat} {Y : State}
    (hst : Stacked (Bs ++ A :: Cs)) (hside : All (fun B => Side B.L B.s A.L.u P τ) Bs)
    (hrun : ∀ i, i ≤ P → run i (stack Cs τ) = stack Cs (run i τ))
    (hpos : ∀ k, k ≤ J → ∃ i j, i ≤ P ∧ (run k Y).pos = (run i (stack Cs τ)).pos + Cell.nsmul j A.L.u) :
    All (fun B => Safe B.L B.s J Y) Bs :=
  All.imp₂ (fun _ hB htB => (hB.through htB.2 hrun).safe hpos) hside (Stacked.inner hst)

/-! ### The cells of the ant of the stretched run -/

/-! ### The highway -/

/-! ### The members of a family are the stretched states -/

/-! ### The three mutual positions of two stretches -/

/-! ### Stacks of the three kinds -/

/-! ### Theorem 3.8 as a special case -/

end LangtonsAnt

open LangtonsAnt in
theorem solution {P : Nat} (hP : 0 < P) {τ : State} {Bs Cs : List Layer} {A : Layer} {s' : Int}
    (hst : Stacked (Bs ++ A :: Cs)) (hc : CrossBackward A.L P τ A.s s')
    (hsC : All (fun C => Safe C.L C.s P τ) Cs) (ht : All (Transp A.L (A.s - 4) s') Cs)
    (hside : All (fun B => Side B.L B.s A.L.u P τ) Bs) :
    run (P * A.n) (stack (Bs ++ A :: Cs) τ) = stack (Bs ++ A.withSeam s' :: Cs) τ ∧
    ∀ t, t < P * A.n → ∃ i j, i < P ∧ j < A.n ∧
      (run t (stack (Bs ++ A :: Cs) τ)).pos = mvs Bs (mvs Cs (run i τ).pos + Cell.nsmul (j + 1) A.L.u) := by
  have hrun : ∀ i, i ≤ P → run i (stack Cs τ) = stack Cs (run i τ) :=
    fun i hi => run_stack i (Stacked.right hst).2 (hsC.imp (fun _ hC => hC.mono hi))
  have hcX : CrossBackward A.L P (stack Cs τ) A.s s' := hc.through hP ht hrun
  have hB := outer_safe hst hside hrun (inserted_backward_pos hP A.n hcX)
  have hY : ∀ t, t ≤ P * A.n →
      run t (stack (Bs ++ A :: Cs) τ) = stack Bs (run t (stretchN A.L A.s A.n (stack Cs τ))) := by
    intro t ht'
    rw [stack_append]
    exact run_stack t (Stacked.left hst) (hB.imp (fun _ h => h.mono ht'))
  refine ⟨?_, fun t ht' => ?_⟩
  · rw [hY _ (Nat.le_refl _), crossing_backward hP A.n (stack Cs τ) A.s s' hcX, stack_append]
    rfl
  · have hi : t % P < P := Nat.mod_lt t hP
    have hj : t / P < A.n := Nat.div_lt_of_lt_mul ht'
    have key := crossing_backward_pos hP A.n (stack Cs τ) A.s s' hcX (t / P) (t % P) hj (Nat.le_of_lt hi)
    have hsub : ∀ q : Nat, q < A.n → A.n - q = (A.n - q - 1) + 1 ∧ A.n - q - 1 < A.n :=
      fun q hq => by omega
    rw [Nat.div_add_mod, (hsub _ hj).1] at key
    refine ⟨t % P, A.n - t / P - 1, hi, (hsub _ hj).2, ?_⟩
    rw [hY t (Nat.le_of_lt ht'), stack_pos, key, hrun _ (Nat.le_of_lt hi), stack_pos]
