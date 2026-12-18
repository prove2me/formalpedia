-- Prove2me | solution 1 for NSWUGHard.theorem_1_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:04:05.730174+00:00
-- url     : https://prove2.me/submissions/5c2dcfa4-b742-4b46-b855-32be40ab61c2

import Mathlib
import Definitions.hex_79.hex_2c.Def_NSWUGHard_Concrete
import Theorems.hex_02.hex_8c.Thm_CookPvsNP_polyTimeComputable_comp
import Definitions.hex_6c.hex_98.Def_NSWUGHard_UGC
import Theorems.hex_66.hex_89.Thm_NSWUGHard_MS_mossel_lower
import Theorems.hex_d1.hex_4b.Thm_NSWUGHard_Red_gap_yes
import Theorems.hex_1c.hex_7b.Thm_NSWUGHard_Red_gap_no
import Theorems.hex_44.hex_24.Thm_NSWUGHard_Cx_print_gap

noncomputable section
open Classical

namespace NSWUGHard.GlueFB

open NSWUGHard Family2Instance

/-- A fixed small Family 2 instance: three agents in one group, two large goods and one good worth
`1` to agent `2`. -/
abbrev I0 (ε : ℚ) : Family2Instance where
  inst := { n := 3, m := 3, val := fun u g => if g.val < 2 then 1 / ε else (if u.val = 2 then 1 else 0) }
  k := 1
  group := fun _ => 0
  large := fun g => if g.val < 2 then some 0 else none

theorem I0_family2 (ε : ℚ) (hε0 : 0 < ε) : IsFamily2 ε (I0 ε) := by
  refine ⟨by show (0:ℕ) < 3; decide, ?_, ?_, ?_, ?_, ?_⟩
  · intro u g; show (0:ℚ) ≤ (if g.val < 2 then 1 / ε else (if u.val = 2 then 1 else 0)); split_ifs <;> positivity
  · intro j j'; rw [Subsingleton.elim (α := Fin 1) j j']
  · intro j
    rw [Subsingleton.elim (α := Fin 1) j 0]
    show 3 * (Finset.univ.filter (fun g : Fin 3 => (if g.val < 2 then some (0:Fin 1) else none) = some 0)).card
      = 2 * (Finset.univ.filter (fun _ : Fin 3 => (0 : Fin 1) = 0)).card
    decide
  · intro g j u h
    show (if g.val < 2 then 1 / ε else (if u.val = 2 then 1 else 0)) = (if (0 : Fin 1) = j then 1 / ε else 0)
    have hj : j = 0 := Subsingleton.elim (α := Fin 1) j 0
    subst hj
    change (if g.val < 2 then some (0 : Fin 1) else none) = some 0 at h
    split_ifs at h with hg
    simp [hg]
  · intro u
    have : (Finset.univ.filter (fun g : Fin 3 => (I0 ε).large g = none)) = {2} := by
      show (Finset.univ.filter (fun g : Fin 3 => (if g.val < 2 then some (0:Fin 1) else none) = none)) = {2}
      decide
    rw [this, Finset.sum_singleton]
    show (if (2 : Fin 3).val < 2 then 1 / ε else (if u.val = 2 then 1 else 0)) ≤ 1 + ε
    have : ¬ ((2 : Fin 3).val < 2) := by decide
    rw [if_neg this]
    split_ifs <;> linarith

/-- The allocation giving good `g` to agent `g`. -/
def X0 : Allocation (Fin 3) (Fin 3) := fun g => some g

theorem I0_vlr (ε : ℚ) (hε0 : 0 < ε) : valuedLargeRecipients ε (I0 ε) X0 = {0, 1} := by
  ext u
  simp only [valuedLargeRecipients, Finset.mem_filter, Finset.mem_univ, true_and, X0, I0,
    Option.some.injEq, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨g, rfl, h1, h2⟩
    fin_cases g <;> simp_all
  · rintro (rfl | rfl)
    · exact ⟨0, rfl, by simp, by simp⟩
    · exact ⟨1, rfl, by simp, by simp⟩

theorem I0_yes (ε : ℚ) (hε0 : 0 < ε) (hε1 : ε < 1) : fam2YesProp ε (I0 ε) := by
  refine ⟨I0_family2 ε hε0, X0, ?_, ?_⟩
  · rw [I0_vlr ε hε0]; rfl
  · intro u hu
    rw [I0_vlr ε hε0] at hu
    have hu2 : u = 2 := by fin_cases u <;> simp_all
    subst hu2
    simp only [bundleValue, X0, AddInstance.realVal, I0, Fin.sum_univ_three]
    norm_num [Fin.ext_iff]
    linarith

theorem mem_fam2Yes (ε : ℚ) (I : Family2Instance) (h : fam2YesProp ε I) : I.enc ∈ fam2Yes ε :=
  ⟨I, h.1, rfl, h.2⟩

theorem mem_fam2No (ε : ℚ) (I : Family2Instance) (h : fam2NoProp ε I) : I.enc ∈ fam2No ε :=
  ⟨I, h.1, rfl, h.2⟩

end NSWUGHard.GlueFB

namespace NSWUGHard.GlueUG

open NSWUGHard

theorem E_nonempty_of_No (L : UGInstance) (hR : 0 < L.R) (δ : ℝ) (h : L.No δ) : L.E.Nonempty := by
  by_contra hE
  rw [Finset.not_nonempty_iff_eq_empty] at hE
  have := h ⟨fun _ => ⟨0, hR⟩, fun _ => ⟨0, hR⟩⟩
  simp [hE] at this

/-- Mossel bound with a rational threshold `τ ≤ 1`. -/
theorem mossel_rat (ε : ℚ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ d : ℕ, 1 ≤ d ∧ ∃ τ : ℚ, 0 < τ ∧ τ ≤ 1 ∧ ∀ (R : ℕ) (f : Cube 2 R → ℝ),
      (∀ x, 0 ≤ f x ∧ f x ≤ 1) → (∀ i : Fin R, degInfluence (q := 2) f d i ≤ (τ : ℝ)) →
      cubeExp (q := 2) f ^ 4 - (ε : ℝ) ≤
        ∑ x : Fin 4 → Fin R → Fin 3, pEps R ε x * ∏ j : Fin 4, f (x j) := by
  obtain ⟨d, hd, τ, hτ, hM⟩ := MS.mossel_lower (ε : ℝ) (by exact_mod_cast hε0) (by exact_mod_cast hε1)
  obtain ⟨t, ht0, ht1⟩ := exists_rat_btwn (lt_min hτ one_pos)
  have ht0' : (0 : ℚ) < t := by exact_mod_cast ht0
  refine ⟨d, hd, t, ht0', ?_, fun R f hf hinf => hM R f hf fun i => (hinf i).trans ?_⟩
  · have : (t : ℝ) ≤ 1 := ht1.le.trans (min_le_right _ _)
    exact_mod_cast this
  · exact ht1.le.trans (min_le_left _ _)

end NSWUGHard.GlueUG

namespace NSWUGHard.GlueG
open NSWUGHard

/-- The fallback GAP instance: one agent, one good of value `2` and size `0`. -/
abbrev G0 : GapInstance where
  n := 1
  m := 1
  val := fun _ _ => 2
  size := fun _ => 0
  cap := fun _ => 1

end NSWUGHard.GlueG

open NSWUGHard NSWUGHard.GlueFB NSWUGHard.GlueUG NSWUGHard.GlueG

theorem solution (hUGC : UGC) (ε : ℝ) (hε : 0 < ε) :
    GAPHardToApprox ((145 / 129 : ℝ) - ε) := by
  obtain ⟨e, he0r, her⟩ := exists_rat_btwn (lt_min (div_pos hε (by norm_num : (0:ℝ) < 3)) (by norm_num : (0 : ℝ) < 1 / 2))
  have he0 : (0 : ℚ) < e := by exact_mod_cast he0r
  have heh : (e : ℝ) ≤ ε / 3 := her.le.trans (min_le_left _ _)
  have he12 : (e : ℝ) ≤ 1 / 2 := her.le.trans (min_le_right _ _)
  have he1 : e < 1 := by
    have : (e : ℝ) < 1 := by linarith
    exact_mod_cast this
  refine ⟨145 / 81 - (e : ℝ), 129 / 81 + 3 * e, by positivity, ?_, ?_⟩
  · nlinarith
  obtain ⟨d, hd, τ, hτ0, hτ1, hM⟩ := mossel_rat e he0 he1
  set δ : ℚ := e * τ ^ 2 / (8 * d) with hδdef
  have hdpos : (0 : ℚ) < d := by exact_mod_cast hd
  have hδ0 : 0 < δ := by positivity
  have hδε : δ ≤ e := by
    rw [hδdef, div_le_iff₀ (by positivity)]
    have : τ ^ 2 ≤ 1 := by nlinarith
    have h8 : (1 : ℚ) ≤ 8 * d := by
      have : (1 : ℚ) ≤ d := by exact_mod_cast hd
      linarith
    nlinarith
  obtain ⟨R, hR, hard⟩ := hUGC (δ : ℝ) (by exact_mod_cast hδ0)
  obtain ⟨g, hgP, hg⟩ := Cx.print_gap e δ hδ0.le R G0.enc
  intro Sym _ _ Lng hL
  obtain ⟨f, hfP, hf⟩ := hard Sym Lng hL
  refine ⟨g ∘ f, CookPvsNP.polyTimeComputable_comp f g hfP hgP, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · obtain ⟨L, hLR, hreg, hY, hfx⟩ := (hf x).1 hx
    simp only [Function.comp, hfx, hg L hLR hreg]
    split_ifs with hE
    · obtain ⟨hnn, X, hXf, hX⟩ := Red.gap_yes e δ he0 he1 hδ0.le hδε L (hLR ▸ hR) hreg hE hY
      exact ⟨_, hnn, rfl, X, hXf, hX⟩
    · refine ⟨G0, ⟨fun i g => by norm_num [G0], fun g => by norm_num [G0], fun i => by norm_num [G0]⟩, rfl, fun _ => some 0, ?_, ?_⟩
      · intro i; simp [G0]
      · simp [utilitarianWelfare, bundleValue, G0, AddInstance.realVal]
        have : (e:ℝ) > 0 := he0r
        linarith
  · obtain ⟨L, hLR, hreg, hN, hfx⟩ := (hf x).2 hx
    have hE := E_nonempty_of_No L (hLR ▸ hR) _ hN
    simp only [Function.comp, hfx, hg L hLR hreg, if_pos hE]
    obtain ⟨hnn, hX⟩ := Red.gap_no e τ d he0 he1 hτ0 hτ1 hd hM L (hLR ▸ hR) hreg hE hN
    exact ⟨_, hnn, rfl, hX⟩
