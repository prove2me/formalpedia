-- Prove2me | solution 1 for LangtonsAnt.Big.wrunL_sound
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:35:28.028163+00:00
-- url     : https://prove2.me/submissions/facdfaa9-0121-49bb-be34-90fb4bd13f89

import Definitions.hex_ff.hex_53.Def_LangtonsAnt_FastBig
import Theorems.hex_d2.hex_37.Thm_LangtonsAnt_Big_wstep_black
import Theorems.hex_2b.hex_8e.Thm_LangtonsAnt_Big_wstep_white

open LangtonsAnt in
theorem solution (o : Cell) : ∀ (n : Nat) (g : ByteArray) (x y : Int) (d : Dir) (g' : ByteArray) (p' : Cell)
    (d' : Dir) (ps : List Cell), Big.wrunL o n g x y d = some ((g', p', d'), ps) →
      Big.wabs o g' p' d' = run n (Big.wabs o g ⟨x, y⟩ d) ∧ ps = posList n (Big.wabs o g ⟨x, y⟩ d)
| 0, g, x, y, d, g', p', d', ps, h => by
    have e := Option.some.inj h
    have e1 : (g, (⟨x, y⟩ : Cell), d) = (g', p', d') := congrArg Prod.fst e
    have e2 : [] = ps := congrArg Prod.snd e
    have eg : g = g' := congrArg Prod.fst e1
    have ep : (⟨x, y⟩ : Cell) = p' := congrArg Prod.fst (congrArg Prod.snd e1)
    have ed : d = d' := congrArg Prod.snd (congrArg Prod.snd e1)
    rw [← eg, ← ep, ← ed, ← e2]
    exact ⟨rfl, rfl⟩
  | n + 1, g, x, y, d, g', p', d', ps, h => by
    unfold Big.wrunL at h
    cases hi : Big.widx o ⟨x, y⟩ with
    | none => rw [hi] at h; exact absurd h (by simp)
    | some i =>
      rw [hi] at h
      dsimp only at h
      by_cases hs : i < g.size
      · rw [dif_pos hs] at h
        by_cases hb : (g[i] != 0) = true
        · rw [if_pos hb] at h
          cases hr : Big.wrunL o n (g.set i 0 hs) (x + d.left.vec.x) (y + d.left.vec.y) d.left with
          | none => rw [hr] at h; exact absurd h (by simp)
          | some v =>
            obtain ⟨⟨g1, p1, d1⟩, ps1⟩ := v
            rw [hr] at h
            have e := Option.some.inj h
            have e1 : (g1, p1, d1) = (g', p', d') := congrArg Prod.fst e
            have e2 : (⟨x, y⟩ : Cell) :: ps1 = ps := congrArg Prod.snd e
            have k : Big.wabs o g1 p1 d1 = run n (Big.wabs o (g.set i 0 hs) ((⟨x, y⟩ : Cell) + d.left.vec) d.left) ∧
                ps1 = posList n (Big.wabs o (g.set i 0 hs) ((⟨x, y⟩ : Cell) + d.left.vec) d.left) :=
              solution o n _ _ _ _ g1 p1 d1 ps1 hr
            rw [Big.wstep_black o g ⟨x, y⟩ d i hi hs hb] at k
            have eg : g1 = g' := congrArg Prod.fst e1
            have ep : p1 = p' := congrArg Prod.fst (congrArg Prod.snd e1)
            have ed : d1 = d' := congrArg Prod.snd (congrArg Prod.snd e1)
            rw [← eg, ← ep, ← ed, ← e2, run_succ]
            refine ⟨k.1, ?_⟩
            show (⟨x, y⟩ : Cell) :: ps1 = (⟨x, y⟩ : Cell) :: posList n (step (Big.wabs o g ⟨x, y⟩ d))
            rw [← k.2]
        · rw [if_neg hb] at h
          cases hr : Big.wrunL o n (g.set i 1 hs) (x + d.right.vec.x) (y + d.right.vec.y) d.right with
          | none => rw [hr] at h; exact absurd h (by simp)
          | some v =>
            obtain ⟨⟨g1, p1, d1⟩, ps1⟩ := v
            rw [hr] at h
            have e := Option.some.inj h
            have e1 : (g1, p1, d1) = (g', p', d') := congrArg Prod.fst e
            have e2 : (⟨x, y⟩ : Cell) :: ps1 = ps := congrArg Prod.snd e
            have k : Big.wabs o g1 p1 d1 = run n (Big.wabs o (g.set i 1 hs) ((⟨x, y⟩ : Cell) + d.right.vec) d.right) ∧
                ps1 = posList n (Big.wabs o (g.set i 1 hs) ((⟨x, y⟩ : Cell) + d.right.vec) d.right) :=
              solution o n _ _ _ _ g1 p1 d1 ps1 hr
            rw [Big.wstep_white o g ⟨x, y⟩ d i hi hs hb] at k
            have eg : g1 = g' := congrArg Prod.fst e1
            have ep : p1 = p' := congrArg Prod.fst (congrArg Prod.snd e1)
            have ed : d1 = d' := congrArg Prod.snd (congrArg Prod.snd e1)
            rw [← eg, ← ep, ← ed, ← e2, run_succ]
            refine ⟨k.1, ?_⟩
            show (⟨x, y⟩ : Cell) :: ps1 = (⟨x, y⟩ : Cell) :: posList n (step (Big.wabs o g ⟨x, y⟩ d))
            rw [← k.2]
      · rw [dif_neg hs] at h
        exact absurd h (by simp)
