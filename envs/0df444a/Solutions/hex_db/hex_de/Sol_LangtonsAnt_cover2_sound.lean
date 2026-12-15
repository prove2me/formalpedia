-- Prove2me | solution 1 for LangtonsAnt.cover2_sound
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:37:11.091999+00:00
-- url     : https://prove2.me/submissions/2d1901b1-5671-434a-91dd-595ed6739e60

import Definitions.hex_be.hex_f1.Def_LangtonsAnt_CoverFamilies
import Theorems.hex_35.hex_bd.Thm_LangtonsAnt_check2_sound
import Theorems.hex_39.hex_ad.Thm_LangtonsAnt_cover1a_sound
import Theorems.hex_cb.hex_b4.Thm_LangtonsAnt_cover1b_sound
import Theorems.hex_49.hex_64.Thm_LangtonsAnt_moveCell_eq_mv
import Theorems.hex_0c.hex_6f.Thm_LangtonsAnt_moveCell_par
import Theorems.hex_d0.hex_01.Thm_LangtonsAnt_moveCell_perp
import Theorems.hex_03.hex_14.Thm_LangtonsAnt_mv_add
import Theorems.hex_6e.hex_64.Thm_LangtonsAnt_perp_of_dot

/-
Single states and families of states with two black cells
(`proofs/langtons_ant/two_black_cells.md`, Sections 6.2 and 6.3).

* `findHighway` runs a state block after block until a certificate of the Highway Lemma
  appears, and returns the first block at which it holds. `findSparse` does the same with
  fewer tests; `single cells = true` implies that the state with these black cells reaches the
  highway (`single_sound`). No certificate from outside is needed.
* A `Fam` is a family of states with two black cells and two parameters `a, b ≥ 0`: each cell is
  moved by `a` periods of a first drift and by `b` periods of a second drift, or not, as four
  flags say. These are the families of Section 6.2.
* `cover1a`, `cover1b`, `cover2` cover a family as in Section 6.3: a base point at the distance
  `δ` above the lower bounds is settled by the checker of `Checker.lean` (`check1`, `check2`),
  which gives all points at or above the base point; the slabs below it are families with one
  parameter less, and a family without parameters is a single state. The numbers `δ` and the
  guards are read from a list of integers, which comes from outside and is not trusted:
  whatever the list is, if the function returns a value, every member of the family reaches
  the highway (`cover1a_sound`, `cover1b_sound`, `cover2_sound`, `coverList_sound`).
-/

namespace LangtonsAnt

/-! ### Lists -/

/-! ### Single states -/

/-! ### Moving a cell -/

theorem mv_comm (f g : Bool) (n m : Nat) (d e : Drift) (z : Cell) :
    mv f n d (mv g m e z) = mv g m e (mv f n d z) := by
  cases f <;> cases g
  · rfl
  · rfl
  · rfl
  · exact Cell.add_right_comm _ _ _

/-- Two stretches, perpendicular or parallel with the first seam at or below the second. -/
theorem moveCell2_eq_mv {d1 d2 : Drift} {s1 s2 : Int} (hpar : d1 = d2 → s1 ≤ s2)
    (hperp : d1 ≠ d2 → Perp d1.lvl d2.lvl) (n1 n2 : Nat) (z : Cell) (f1 f2 : Bool)
    (h1 : f1 = decide (s1 ≤ d1.lev z)) (h2 : f2 = decide (s2 ≤ d2.lev z)) :
    moveCell d1.lvl s1 n1 (moveCell d2.lvl s2 n2 z) = mv f1 n1 d1 (mv f2 n2 d2 z) := by
  by_cases hd : d1 = d2
  · subst hd
    have hs := hpar rfl
    rw [moveCell_par hs]
    by_cases a1 : d1.lvl.lev z < s1
    · have b1 : ¬ s1 ≤ d1.lev z := by
        have : d1.lev z < s1 := a1
        omega
      have b2 : ¬ s2 ≤ d1.lev z := by omega
      rw [if_pos a1, h1, h2, decide_eq_false b1, decide_eq_false b2]
      rfl
    · have b1 : s1 ≤ d1.lev z := by
        have : ¬ d1.lev z < s1 := a1
        omega
      rw [if_neg a1, h1, decide_eq_true b1]
      by_cases a2 : d1.lvl.lev z < s2
      · have b2 : ¬ s2 ≤ d1.lev z := by
          have : d1.lev z < s2 := a2
          omega
        rw [if_pos a2, h2, decide_eq_false b2]
        rfl
      · have b2 : s2 ≤ d1.lev z := by
          have : ¬ d1.lev z < s2 := a2
          omega
        rw [if_neg a2, h2, decide_eq_true b2]
        rfl
  · rw [moveCell_perp (hperp hd), moveCell_eq_mv d2 s2 n2 z f2 h2]
    by_cases a1 : d1.lvl.lev z < s1
    · have b1 : ¬ s1 ≤ d1.lev z := by
        have : d1.lev z < s1 := a1
        omega
      rw [if_pos a1, h1, decide_eq_false b1]
      rfl
    · have b1 : s1 ≤ d1.lev z := by
        have : ¬ d1.lev z < s1 := a1
        omega
      rw [if_neg a1, h1, decide_eq_true b1]
      rfl

/-! ### Families -/

theorem Fam.c1_add (F : Fam) (a b n1 n2 : Nat) :
    F.c1 (a + n1) (b + n2) = mv F.m11 n1 F.d1 (mv F.m12 n2 F.d2 (F.c1 a b)) := by
  show mv F.m12 (b + n2) F.d2 (mv F.m11 (a + n1) F.d1 F.z1)
      = mv F.m11 n1 F.d1 (mv F.m12 n2 F.d2 (mv F.m12 b F.d2 (mv F.m11 a F.d1 F.z1)))
  rw [mv_add, mv_add, mv_comm F.m11 F.m12 n1 n2, mv_comm F.m11 F.m12 n1 b]

theorem Fam.c2_add (F : Fam) (a b n1 n2 : Nat) :
    F.c2 (a + n1) (b + n2) = mv F.m21 n1 F.d1 (mv F.m22 n2 F.d2 (F.c2 a b)) := by
  show mv F.m22 (b + n2) F.d2 (mv F.m21 (a + n1) F.d1 F.z2)
      = mv F.m21 n1 F.d1 (mv F.m22 n2 F.d2 (mv F.m22 b F.d2 (mv F.m21 a F.d1 F.z2)))
  rw [mv_add, mv_add, mv_comm F.m21 F.m22 n1 n2, mv_comm F.m21 F.m22 n1 b]

/-! ### Reading a guard -/

/-! ### Covering a family -/

theorem flagsOK_sound {d : Drift} {lo : Int} {c1 : Cell} {f1 : Bool} {c2 : Cell} {f2 : Bool}
    (h : flagsOK d lo c1 f1 c2 f2 = true) :
    f1 = decide (lo + 4 ≤ d.lev c1) ∧ f2 = decide (lo + 4 ≤ d.lev c2) := by
  unfold flagsOK at h
  rw [Bool.and_eq_true] at h
  exact ⟨of_decide_eq_true h.1, of_decide_eq_true h.2⟩

theorem slabsB_sound {F : Fam} {lb : Nat} : ∀ (cnt la : Nat) (toks rest : List Int),
    slabsB F lb cnt la toks = some rest → ∀ a, la ≤ a → a < la + cnt → ∀ b, lb ≤ b → Good (F.at a b)
  | 0, _, _, _, _, a, h1, h2, _, _ => by omega
  | cnt + 1, la, toks, rest, h, a, h1, h2, b, hb => by
    unfold slabsB at h
    cases hc : cover1b F la lb toks with
    | none => rw [hc] at h; exact absurd h (by simp)
    | some toks' =>
      rw [hc] at h
      by_cases e : a = la
      · rw [e]
        exact cover1b_sound hc b hb
      · exact slabsB_sound cnt (la + 1) toks' rest h a (by omega) (by omega) b hb

theorem slabsA_sound {F : Fam} {la : Nat} : ∀ (cnt lb : Nat) (toks rest : List Int),
    slabsA F la cnt lb toks = some rest → ∀ b, lb ≤ b → b < lb + cnt → ∀ a, la ≤ a → Good (F.at a b)
  | 0, _, _, _, _, b, h1, h2, _, _ => by omega
  | cnt + 1, lb, toks, rest, h, b, h1, h2, a, ha => by
    unfold slabsA at h
    cases hc : cover1a F la lb toks with
    | none => rw [hc] at h; exact absurd h (by simp)
    | some toks' =>
      rw [hc] at h
      by_cases e : b = lb
      · rw [e]
        exact cover1a_sound hc a ha
      · exact slabsA_sound cnt (lb + 1) toks' rest h b (by omega) (by omega) a ha

/-- What `check2` tests about the two directions. -/
theorem check2_dirs {d1 : Drift} {lo1 : Int} {d2 : Drift} {lo2 : Int} {cells : List Cell} {w : Drift}
    {final : Nat} {evs : List (Nat × Ev)} (h : check2 d1 lo1 d2 lo2 cells w final evs = true) :
    (d1 = d2 → lo1 + 4 ≤ lo2 + 4) ∧ (d1 ≠ d2 → Perp d1.lvl d2.lvl) := by
  unfold check2 at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨_, h5⟩ := h
  by_cases hd : d1 = d2
  · rw [if_pos hd, Bool.and_eq_true] at h5
    have := of_decide_eq_true h5.1
    exact ⟨fun _ => by omega, fun hne => absurd hd hne⟩
  · rw [if_neg hd, Bool.and_eq_true] at h5
    exact ⟨fun e => absurd e hd, fun _ => perp_of_dot (of_decide_eq_true h5.1)⟩

/-! ### A list of families -/

end LangtonsAnt

open LangtonsAnt in
theorem solution {F : Fam} {la lb : Nat} {toks rest : List Int}
    (h : cover2 F la lb toks = some rest) : ∀ a b, la ≤ a → lb ≤ b → Good (F.at a b) := by
  cases toks with
  | nil => simp [cover2] at h
  | cons delta toks =>
    unfold cover2 at h
    dsimp only at h
    cases hg : readGuard 2 toks with
    | none => rw [hg] at h; exact absurd h (by simp)
    | some g =>
      obtain ⟨final, w, evs, rest0⟩ := g
      rw [hg] at h
      dsimp only at h
      by_cases ht : (decide (0 ≤ delta) && flagsOK F.d1 (loOf F.d1 (F.c1 (la + delta.toNat) (lb + delta.toNat)) F.m11
              (F.c2 (la + delta.toNat) (lb + delta.toNat)) F.m21)
            (F.c1 (la + delta.toNat) (lb + delta.toNat)) F.m11
            (F.c2 (la + delta.toNat) (lb + delta.toNat)) F.m21 &&
          flagsOK F.d2 (loOf F.d2 (F.c1 (la + delta.toNat) (lb + delta.toNat)) F.m12
              (F.c2 (la + delta.toNat) (lb + delta.toNat)) F.m22)
            (F.c1 (la + delta.toNat) (lb + delta.toNat)) F.m12
            (F.c2 (la + delta.toNat) (lb + delta.toNat)) F.m22 &&
          check2 F.d1 (loOf F.d1 (F.c1 (la + delta.toNat) (lb + delta.toNat)) F.m11
              (F.c2 (la + delta.toNat) (lb + delta.toNat)) F.m21)
            F.d2 (loOf F.d2 (F.c1 (la + delta.toNat) (lb + delta.toNat)) F.m12
              (F.c2 (la + delta.toNat) (lb + delta.toNat)) F.m22)
            (F.at (la + delta.toNat) (lb + delta.toNat)) w final evs) = true
      · rw [if_pos ht] at h
        simp only [Bool.and_eq_true] at ht
        obtain ⟨⟨⟨_, h1⟩, h2⟩, h3⟩ := ht
        obtain ⟨f11, f21⟩ := flagsOK_sound h1
        obtain ⟨f12, f22⟩ := flagsOK_sound h2
        obtain ⟨hpar, hperp⟩ := check2_dirs h3
        cases hs : slabsB F lb delta.toNat la rest0 with
        | none => rw [hs] at h; exact absurd h (by simp)
        | some rest1 =>
          rw [hs] at h
          intro a b ha hb
          by_cases hlta : a < la + delta.toNat
          · exact slabsB_sound delta.toNat la rest0 rest1 hs a ha hlta b hb
          · by_cases hltb : b < lb + delta.toNat
            · exact slabsA_sound delta.toNat lb rest1 rest h b hb hltb a (by omega)
            · have key := check2_sound h3 (a - (la + delta.toNat)) (b - (lb + delta.toNat))
              refine ⟨w, ?_⟩
              have ea : a = la + delta.toNat + (a - (la + delta.toNat)) := by omega
              have eb : b = lb + delta.toNat + (b - (lb + delta.toNat)) := by omega
              have e1 : F.c1 a b = mv F.m11 (a - (la + delta.toNat)) F.d1
                  (mv F.m12 (b - (lb + delta.toNat)) F.d2 (F.c1 (la + delta.toNat) (lb + delta.toNat))) := by
                have := F.c1_add (la + delta.toNat) (lb + delta.toNat) (a - (la + delta.toNat))
                  (b - (lb + delta.toNat))
                rw [← ea, ← eb] at this
                exact this
              have e2 : F.c2 a b = mv F.m21 (a - (la + delta.toNat)) F.d1
                  (mv F.m22 (b - (lb + delta.toNat)) F.d2 (F.c2 (la + delta.toNat) (lb + delta.toNat))) := by
                have := F.c2_add (la + delta.toNat) (lb + delta.toNat) (a - (la + delta.toNat))
                  (b - (lb + delta.toNat))
                rw [← ea, ← eb] at this
                exact this
              have em : member2 F.d1 (loOf F.d1 (F.c1 (la + delta.toNat) (lb + delta.toNat)) F.m11
                    (F.c2 (la + delta.toNat) (lb + delta.toNat)) F.m21 + 4)
                  F.d2 (loOf F.d2 (F.c1 (la + delta.toNat) (lb + delta.toNat)) F.m12
                    (F.c2 (la + delta.toNat) (lb + delta.toNat)) F.m22 + 4)
                  (F.at (la + delta.toNat) (lb + delta.toNat))
                  (a - (la + delta.toNat)) (b - (lb + delta.toNat)) = ofCells (F.at a b) := by
                show ofCells [moveCell F.d1.lvl _ _ (moveCell F.d2.lvl _ _ (F.c1 (la + delta.toNat) (lb + delta.toNat))),
                  moveCell F.d1.lvl _ _ (moveCell F.d2.lvl _ _ (F.c2 (la + delta.toNat) (lb + delta.toNat)))]
                    = ofCells [F.c1 a b, F.c2 a b]
                rw [moveCell2_eq_mv hpar hperp _ _ _ F.m11 F.m12 f11 f12,
                  moveCell2_eq_mv hpar hperp _ _ _ F.m21 F.m22 f21 f22, ← e1, ← e2]
              rw [em] at key
              exact key
      · rw [if_neg ht] at h
        exact absurd h (by simp)
