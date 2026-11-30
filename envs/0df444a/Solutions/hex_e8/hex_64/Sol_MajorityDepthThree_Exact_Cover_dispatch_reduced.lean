-- Prove2me | solution 1 for MajorityDepthThree.Exact.Cover.dispatch_reduced
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T21:19:44.056591+00:00
-- url     : https://prove2.me/submissions/61623827-62ad-442a-a600-834a56a92f4d

import Definitions.hex_1b.hex_7b.Def_MajorityDepthThree_Exact_CoverInduction
import Theorems.hex_d1.hex_75.Thm_MajorityDepthThree_Exact_Cover_constants
import Theorems.hex_f1.hex_55.Thm_MajorityDepthThree_Exact_Cover_case_S2
import Theorems.hex_65.hex_5f.Thm_MajorityDepthThree_Exact_Cover_case_S3_overlap
import Theorems.hex_15.hex_1a.Thm_MajorityDepthThree_Exact_Cover_case_S3_disjoint
import Theorems.hex_45.hex_04.Thm_MajorityDepthThree_Exact_Cover_dispatch_S4
import Theorems.hex_8b.hex_45.Thm_MajorityDepthThree_Exact_Cover_dispatch_S1

set_option autoImplicit false

namespace MajorityDepthThree.Exact.DISPAux

theorem disp_mono_eq {α : Type} [DecidableEq α] {F : CNF α} (hm : Monotone F)
    {c : Clause α} (hc : c ∈ F) : c = (c.1, (∅ : Finset α)) := by
  rcases c with ⟨c1, c2⟩
  have := hm _ hc
  simp only at this
  simp [this]

theorem disp_twoClause_eq {α : Type} [DecidableEq α] {F : CNF α} (hm : Monotone F) :
    twoClauseCount F = (F.filter (fun c => c.1.card = 2)).card := by
  classical
  unfold twoClauseCount
  congr 1
  ext c
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    have := hm _ h1
    simpa [Clause.width, this] using h2
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    have := hm _ h1
    simpa [Clause.width, this] using h2

end MajorityDepthThree.Exact.DISPAux

open MajorityDepthThree.Exact MajorityDepthThree.Exact.DISPAux

theorem solution {α : Type} [DecidableEq α] (V : Finset α) (F : CNF α)
    (hv : ValidCNF V F) (hm : Monotone F) (hw : Width 3 F) (hIH : CoverIH α V.card)
    (hred : Reduced F) :
    coverValue (transversals V F) r q ≤ coverBudget (twoClauseCount F) * p ^ V.card := by
  classical
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hc0, -, -, -, -, -, -, -, -, -, -, hb, hanti,
    hb0, hb1, hb2, hb3⟩ := Cover.constants
  have hT := disp_twoClause_eq hm (F := F)
  set E := F.filter (fun c => c.1.card = 2) with hE
  have hmemE : ∀ c, c ∈ E ↔ c ∈ F ∧ c.1.card = 2 := fun c => by simp [hE]
  rcases Nat.lt_or_ge (twoClauseCount F) 3 with hlt | hge
  swap
  · rw [hb3 _ hge]; exact Cover.dispatch_S4 V F hv hm hw hIH hred hge
  interval_cases hk : twoClauseCount F
  · -- no 2-clauses
    rw [hb0, one_mul]
    apply Cover.dispatch_S1 V F hv hm hw hIH
    intro e he
    have h2 := hred.1 e he
    have h3 : e.1.card ≤ 3 := by
      have := hw e he; simpa [Clause.width, hm e he] using this
    have hne : e.1.card ≠ 2 := by
      intro h
      have : e ∈ E := (hmemE e).2 ⟨he, h⟩
      have hE0 : E.card = 0 := by rw [← hT]
      rw [Finset.card_eq_zero] at hE0
      simp [hE0] at this
    omega
  · -- one 2-clause
    rw [hb1]
    have hE1 : E.card = 1 := by rw [← hT]
    obtain ⟨e, he⟩ := Finset.card_eq_one.mp hE1
    have heE : e ∈ E := by rw [he]; exact Finset.mem_singleton_self e
    obtain ⟨heF, hec⟩ := (hmemE e).1 heE
    obtain ⟨a, b, hab, hab'⟩ := Finset.card_eq_two.mp hec
    have heq : e = (({a, b} : Finset α), (∅ : Finset α)) := by
      rw [disp_mono_eq hm heF, hab']
    apply Cover.case_S2 V F hv hm hw hIH hred a b hab (heq ▸ heF)
    intro c hc hc2 _
    have : c ∈ E := (hmemE c).2 ⟨hc, hc2⟩
    rw [he, Finset.mem_singleton] at this
    rw [this, heq]
  · -- two 2-clauses
    rw [hb2]
    have hE2 : E.card = 2 := by rw [← hT]
    obtain ⟨e1, e2, h12, he⟩ := Finset.card_eq_two.mp hE2
    have h1E : e1 ∈ E := by rw [he]; simp
    have h2E : e2 ∈ E := by rw [he]; simp
    obtain ⟨h1F, h1c⟩ := (hmemE e1).1 h1E
    obtain ⟨h2F, h2c⟩ := (hmemE e2).1 h2E
    obtain ⟨a, b, hab, hab'⟩ := Finset.card_eq_two.mp h1c
    obtain ⟨c, d, hcd, hcd'⟩ := Finset.card_eq_two.mp h2c
    have he1 : e1 = (({a, b} : Finset α), (∅ : Finset α)) := by
      rw [disp_mono_eq hm h1F, hab']
    have he2 : e2 = (({c, d} : Finset α), (∅ : Finset α)) := by
      rw [disp_mono_eq hm h2F, hcd']
    have hF1 : (({a, b} : Finset α), (∅ : Finset α)) ∈ F := he1 ▸ h1F
    have hF2 : (({c, d} : Finset α), (∅ : Finset α)) ∈ F := he2 ▸ h2F
    have hne : ({a, b} : Finset α) ≠ {c, d} := by
      intro h; apply h12; rw [he1, he2, h]
    by_cases hac : a = c
    · subst hac
      have hbd : b ≠ d := by intro h; subst h; exact hne rfl
      exact Cover.case_S3_overlap V F hv hm hw hIH a b d hab hcd hbd hF1 hF2
    by_cases had : a = d
    · subst had
      have hbc : b ≠ c := by intro h; subst h; exact hne (Finset.pair_comm _ _)
      have hF2' : (({a, c} : Finset α), (∅ : Finset α)) ∈ F := by
        rw [Finset.pair_comm]; exact hF2
      exact Cover.case_S3_overlap V F hv hm hw hIH a b c hab (Ne.symm hcd) hbc hF1 hF2'
    by_cases hbc : b = c
    · subst hbc
      have had' : a ≠ d := had
      have hF1' : (({b, a} : Finset α), (∅ : Finset α)) ∈ F := by
        rw [Finset.pair_comm]; exact hF1
      exact Cover.case_S3_overlap V F hv hm hw hIH b a d (Ne.symm hab) hcd had' hF1' hF2
    by_cases hbd : b = d
    · subst hbd
      have hF1' : (({b, a} : Finset α), (∅ : Finset α)) ∈ F := by
        rw [Finset.pair_comm]; exact hF1
      have hF2' : (({b, c} : Finset α), (∅ : Finset α)) ∈ F := by
        rw [Finset.pair_comm]; exact hF2
      exact Cover.case_S3_overlap V F hv hm hw hIH b a c (Ne.symm hab) (Ne.symm hcd) hac hF1' hF2'
    apply Cover.case_S3_disjoint V F hv hm hw hIH hred a b c d hab hac had hbc hbd hcd hF1 hF2
    intro g hg hg2 hgab
    have : g ∈ E := (hmemE g).2 ⟨hg, hg2⟩
    rw [he, Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with h | h
    · rw [h, he1]
    · exfalso
      rw [h, he2] at hgab
      simp only [Finset.mem_insert, Finset.mem_singleton] at hgab
      tauto
