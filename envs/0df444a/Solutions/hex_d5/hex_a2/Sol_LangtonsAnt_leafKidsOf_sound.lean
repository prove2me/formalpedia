-- Prove2me | solution 1 for LangtonsAnt.leafKidsOf_sound
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:37:35.395074+00:00
-- url     : https://prove2.me/submissions/5f22fc2a-dcf3-4938-ae04-c56bb51a8749

import Definitions.hex_86.hex_06.Def_LangtonsAnt_Kids
import Theorems.hex_71.hex_cf.Thm_LangtonsAnt_chainLists_sound
import Theorems.hex_ac.hex_ee.Thm_LangtonsAnt_firstAt_cons
import Theorems.hex_98.hex_16.Thm_LangtonsAnt_kd_nsmul_add
import Theorems.hex_10.hex_7a.Thm_LangtonsAnt_kidCell_at
import Theorems.hex_3e.hex_ac.Thm_LangtonsAnt_kidOf_spec
import Theorems.hex_07.hex_a3.Thm_LangtonsAnt_lineCell_at
import Theorems.hex_c9.hex_6f.Thm_LangtonsAnt_lineCell_length
import Theorems.hex_35.hex_93.Thm_LangtonsAnt_moveBy_eq
import Theorems.hex_50.hex_c4.Thm_LangtonsAnt_noMeet_sound
import Theorems.hex_0b.hex_c2.Thm_LangtonsAnt_parCell_at
import Theorems.hex_26.hex_5a.Thm_LangtonsAnt_shiftBy_tot

/-
The states with one more cell behind a family with a guard.

A box that is the family of a line (`leafFits` of `CoverBox.lean`) is a leaf of a covering. If the
covering is to go one cell deeper, the leaf needs its *kids*: boxes that contain every state that
arises from a member of the family by one more contact. `leafKids` computes them:

* the cells of the line are matched with the cells of the box, whose first cell is the cell that
  was met last (`matchCells`);
* the time `tb` at which the ant of the base state first stands on that cell is found by a run,
  and `chainLists` gives the cells of the ant of every member before and after the corresponding
  time `T(ν)` of its own run;
* a test makes sure that the ant of no member stands on the last cell before the time `T(ν)`
  (`noMeet`, for every entry before that time), and that it does stand on it at that time (the
  stretches that move the cell are those of the start). So `T(ν)` is the time of the contact;
* every entry after that time gives a box with one more cell and one more parameter
  (`KidsParam.lean`). An entry of a step is left out if the same cell with the same stretches is
  an entry of a step before the contact: the ant of every member has been there. Of the entries
  of the final highway only the hindmost of every class are taken, and of their families the
  first members on which the ant has stood before the contact are left out.

`leafKids_sound`: if every kid is closed to the depth `r`, every member of the box whose ant
meets its first cell for the first time at some time is closed to the depth `r + 1`.
-/

namespace LangtonsAnt

/-! ### Sets of keys -/

theorem mem_dedupB {l : List Box} {x : Box} (h : x ∈ l) : x ∈ dedupB l := by
  apply Std.HashSet.mem_toList.mpr
  apply Std.HashSet.mem_iff_contains.mpr
  rw [Std.HashSet.contains_ofList]
  exact List.contains_iff_mem.mpr h

/-! ### The kids of an entry -/

/-! ### The entries of the final highway -/

theorem hwShift_at (ν : Nat → Nat) {e' e : Entry} {m : Nat} (h : hwShift e' e m = true) (j : Nat) :
    e.at ν j = e'.at ν (j + m) := by
  unfold hwShift at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, _⟩ := h
  have e1 : e.cell = e'.cell + Cell.nsmul m e'.dir.vec := of_decide_eq_true h1
  have e2 : e.inner = e'.inner := of_decide_eq_true h2
  have e3 : e.dir = e'.dir := of_decide_eq_true h3
  show shiftBy ν e.outer (shiftBy ν e.inner e.cell + Cell.nsmul j e.dir.vec)
    = shiftBy ν e'.outer (shiftBy ν e'.inner e'.cell + Cell.nsmul (j + m) e'.dir.vec)
  rw [List.isEmpty_iff.mp h4, List.isEmpty_iff.mp h5, e1, e2, e3]
  show shiftBy ν e'.inner (e'.cell + Cell.nsmul m e'.dir.vec) + Cell.nsmul j e'.dir.vec
    = shiftBy ν e'.inner e'.cell + Cell.nsmul (j + m) e'.dir.vec
  rw [shiftBy_tot, shiftBy_tot, kd_nsmul_add]
  apply Cell.ext <;> simp only [Cell.add_x, Cell.add_y] <;> omega

/-- **The cell of every entry is the cell of a member of a box**, or the ant has stood on it before
the contact, or it is a cell of the state. -/
theorem kidsOf_spec {ns : Nat} {steps post : List Entry} {par : Box}
    (hok : ∀ e, e ∈ post → e.idsOk ns = true) (hcov : hwCovered post = true)
    (hpar : ∀ c, c ∈ par → c.2.length = ns) (ν : Nat → Nat) {z : Cell} (hz : Listed ν post z) :
    (∃ e', e' ∈ steps ∧ e'.at ν 0 = z) ∨ (z ∈ boxAt par ν) ∨
    ∃ K, K ∈ kidsOf ns (beforeSet steps) par post ∧ ∃ ρ, boxAt K ρ = z :: boxAt par ν := by
  obtain ⟨e, he, j, hj, ez⟩ := hz
  by_cases hall : isAll e = true
  · -- an entry of the final highway: go to the hindmost entry of its class
    have hef : e ∈ post.filter isAll := List.mem_filter.mpr ⟨he, hall⟩
    obtain ⟨e', he', hm⟩ := List.any_eq_true.mp (List.all_eq_true.mp hcov e hef)
    obtain ⟨m, _, hsh⟩ := List.any_eq_true.mp hm
    have he'post : e' ∈ post := (List.mem_filter.mp (List.mem_filter.mp he').1).1
    have hrange' : e'.range.ok ν (j + m) := by
      have h1 : isAll e' = true := (List.mem_filter.mp (List.mem_filter.mp he').1).2
      unfold isAll at h1
      cases hr : e'.range with
      | all => trivial
      | point => rw [hr] at h1; cases h1
      | below i => rw [hr] at h1; cases h1
      | upto i => rw [hr] at h1; cases h1
    rw [ez, hwShift_at ν hsh j]
    rcases kidOf_spec (steps := steps) (hok e' he'post) hpar ν (j + m) hrange' with h | h | ⟨K, hK, ρ, hρ⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨K, List.mem_append_right _ (List.mem_filterMap.mpr ⟨e', he', hK⟩), ρ, hρ⟩)
  · rw [ez]
    rcases kidOf_spec (steps := steps) (hok e he) hpar ν j hj with h | h | ⟨K, hK, ρ, hρ⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · refine Or.inr (Or.inr ⟨K, List.mem_append_left _ (List.mem_filterMap.mpr ⟨e, ?_, hK⟩), ρ, hρ⟩)
      exact List.mem_filter.mpr ⟨he, by simp [hall]⟩

/-! ### The cells of the line and the cells of the box -/

/-! ### The kids of a leaf -/

end LangtonsAnt

open LangtonsAnt in
theorem solution {r ns : Nat} {ds : List (SDrift × Int)} {cells : List Cell} {w : Drift}
    {final : Nat} {evs : List (Nat × EvQ)} {tb : Nat} {CL : ChainL} {b : Cell} {rest : List Cell}
    {kids : List Box}
    (hCL : chainLists ds cells w final evs tb = some CL)
    (hb : (run tb (ofCells cells)).pos = b)
    (hk : leafKidsOf ns (specs0 0 ds) (b :: rest) CL = some kids)
    (hkids : ∀ K, K ∈ kids → ∀ ρ t, FirstAt (boxAt K ρ) t → Closed r (boxAt K ρ) (t + 1))
    (ν : Nat → Nat) (ζ : List Cell) (hζ : ζ = (b :: rest).map (moveBy ν (specs0 0 ds)))
    (hstate : ofCells ζ = memberL ν (specs0 0 ds) cells) :
    ∀ t, FirstAt ζ t → Closed (r + 1) ζ (t + 1) := by
  intro t hfirst
  obtain ⟨hw, hpre, hexact, hpost, hat⟩ := chainLists_sound hCL ν
  rw [← hstate] at hw hpre hexact hpost hat
  -- the tests
  unfold leafKidsOf at hk
  dsimp only at hk
  by_cases hchk : ((b :: rest).all (fun z => idsBelow ns (movedOf (specs0 0 ds) z)) &&
        (CL.steps ++ CL.cross).all (Entry.idsOk ns) && CL.post.all (Entry.idsOk ns) &&
        decide (movedOf CL.specs b = movedOf (specs0 0 ds) b) &&
        (CL.steps ++ CL.cross).all (fun e => noMeet (kidCell ns e) (parCell e.split (lineCell ns (specs0 0 ds) b))) &&
        hwCovered CL.post) = true
  · rw [if_pos hchk] at hk
    have ekids := Option.some.inj hk
    simp only [Bool.and_eq_true] at hchk
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hchk
    have hids : ∀ z, z ∈ b :: rest → idsBelow ns (movedOf (specs0 0 ds) z) = true :=
      fun z hz => List.all_eq_true.mp h1 z hz
    have hside : movedOf CL.specs b = movedOf (specs0 0 ds) b := of_decide_eq_true h4
    -- the cells of the state, as cells of a box
    have hpar : ∀ c, c ∈ (b :: rest).map (lineCell ns (specs0 0 ds)) → c.2.length = ns := by
      intro c hc
      obtain ⟨z, _, e⟩ := List.mem_map.mp hc
      rw [← e]
      exact lineCell_length ns _ z
    have hparAt : boxAt ((b :: rest).map (lineCell ns (specs0 0 ds))) ν = ζ := by
      rw [hζ]
      show ((b :: rest).map (lineCell ns (specs0 0 ds))).map (bcellAt ν) = (b :: rest).map (moveBy ν (specs0 0 ds))
      rw [List.map_map]
      exact List.map_congr_left (fun z hz => lineCell_at ns _ z (hids z hz) ν)
    have hbν : bcellAt ν (lineCell ns (specs0 0 ds) b) = moveBy ν (specs0 0 ds) b :=
      lineCell_at ns _ b (hids b List.mem_cons_self) ν
    -- the first cell of the list
    have hζ' : ζ = moveBy ν (specs0 0 ds) b :: rest.map (moveBy ν (specs0 0 ds)) := hζ
    rw [hζ'] at hfirst
    obtain ⟨hp, hf⟩ := hfirst
    rw [← hζ'] at hp hf
    -- at the time `tb + ins ν CL.pre` the ant stands on it
    have hT : (run (tb + ins ν CL.pre) (ofCells ζ)).pos = moveBy ν (specs0 0 ds) b := by
      rw [hat, hb, moveBy_eq, hside, ← moveBy_eq]
    -- and not before
    have hnot : ∀ s, s < tb + ins ν CL.pre → (run s (ofCells ζ)).pos ≠ moveBy ν (specs0 0 ds) b := by
      intro s hs eq
      obtain ⟨e, he, j, hj, ez⟩ := hpre s hs
      have hok : e.idsOk ns = true := List.all_eq_true.mp h2 e he
      have hno := noMeet_sound (List.all_eq_true.mp h5 e he) (kidNu ns e ν j)
      apply hno
      rw [kidCell_at hok ν j hj, parCell_at hok ν j hj _ (lineCell_length ns _ b), hbν, ← ez, eq]
    have et : t = tb + ins ν CL.pre := by
      apply Nat.le_antisymm
      · apply Nat.le_of_not_lt
        intro hlt
        exact hf _ hlt hT
      · apply Nat.le_of_not_lt
        intro hlt
        exact hnot t hlt hp
    refine ⟨⟨w, hw⟩, ?_⟩
    intro z t' ht' hz hpos hfirst'
    have hlisted : Listed ν CL.post z := by
      rw [← hpos]
      exact hpost t' (by omega)
    rcases kidsOf_spec (steps := CL.steps) (fun e he => List.all_eq_true.mp h3 e he) h6 hpar ν hlisted
      with ⟨e', he', eq⟩ | hmem | ⟨K, hK, ρ, hρ⟩
    · -- the ant has stood on the cell before
      exfalso
      obtain ⟨s, hs, es⟩ := hexact e' he'
      exact hfirst' s (by omega) (by rw [es, eq])
    · -- the cell is a cell of the state
      exfalso
      rw [hparAt] at hmem
      exact hz hmem
    · rw [hparAt] at hρ
      have hmemK : K ∈ kids := by
        rw [← ekids]
        exact mem_dedupB hK
      have key := hkids K hmemK ρ t' (by rw [hρ]; exact firstAt_cons hpos hfirst')
      rw [hρ] at key
      exact key
  · rw [if_neg hchk] at hk
    exact absurd hk (by simp)
