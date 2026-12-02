-- Prove2me | solution 1 for OnlineCRS.Combine.lemma_2_11_combination_selectable
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:01:17.703185+00:00
-- url     : https://prove2.me/submissions/cbd1385a-af14-41dc-b2f5-462fa06f0b3a

import Definitions.hex_15.hex_77.Def_OnlineCRS_Combine_IsRelaxation
import Mathlib.Combinatorics.SetFamily.FourFunctions
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Definitions.hex_56.hex_10.Def_OnlineCRS_Combine_DownClosed
import Definitions.hex_ed.hex_14.Def_OnlineCRS_Combine_chi
import Definitions.hex_74.hex_0f.Def_OnlineCRS_Combine_activeProb
import Definitions.hex_41.hex_ec.Def_OnlineCRS_Combine_GreedyOCRS
import Definitions.hex_b3.hex_6c.Def_OnlineCRS_Combine_selectProb
import Definitions.hex_dc.hex_75.Def_OnlineCRS_Combine_IsSelectable
import Definitions.hex_f4.hex_2b.Def_OnlineCRS_Combine_combine
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option Elab.async false
open scoped Pointwise
/- Helpers adapted from the verified public submission 33ca7ed3-cacd-45a6-afd0-c612eef828f4 by Nickrobbins95, for Theorem 1.9 of Feldman, Svensson and Zenklusen. -/
namespace MaxA3bCombine
open OnlineCRS.Combine
variable {N : Type*} [Fintype N] [DecidableEq N]
/-- product form of `activeProb` -/
def ap (x : N → ℝ) (A : Finset N) : ℝ := ∏ e, if e ∈ A then x e else 1 - x e

lemma activeProb_eq_ap (x : N → ℝ) (A : Finset N) : activeProb x A = ap x A := by
  unfold activeProb ap
  rw [← Finset.prod_mul_prod_compl A]
  congr 1
  · apply Finset.prod_congr rfl
    intro e he
    rw [if_pos he]
  · apply Finset.prod_congr rfl
    intro e he
    rw [if_neg (Finset.mem_compl.mp he)]

lemma ap_nonneg (x : N → ℝ) (hx : ∀ e, 0 ≤ x e ∧ x e ≤ 1) (A : Finset N) : 0 ≤ ap x A := by
  unfold ap
  apply Finset.prod_nonneg
  intro e _
  split_ifs
  · exact (hx e).1
  · linarith [(hx e).2]

lemma ap_mul (x : N → ℝ) (A B : Finset N) :
    ap x A * ap x B = ap x (A ∩ B) * ap x (A ∪ B) := by
  unfold ap
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro e _
  by_cases ha : e ∈ A <;> by_cases hb : e ∈ B <;>
    simp [ha, hb, Finset.mem_inter, Finset.mem_union]; ring

lemma ap_sum (x : N → ℝ) : ∑ A : Finset N, ap x A = 1 := by
  have h := Fintype.prod_add (fun e => x e) (fun e => 1 - x e)
  simp only [add_sub_cancel, Finset.prod_const_one] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro A _
  rw [← activeProb_eq_ap]
  rfl

lemma harris_general (μ : Finset N → ℝ) (hμ0 : 0 ≤ μ)
    (hμ : ∀ A B, μ A * μ B ≤ μ (A ∩ B) * μ (A ∪ B))
    (f g : Finset N → ℝ) (hf0 : 0 ≤ f) (hg0 : 0 ≤ g) (hf : Antitone f) (hg : Antitone g) :
    (∑ A, μ A * f A) * ∑ A, μ A * g A ≤ (∑ A, μ A) * ∑ A, μ A * (f A * g A) := by
  have key := fkg (α := (Finset N)ᵒᵈ) (μ := μ ∘ OrderDual.ofDual) (f := f ∘ OrderDual.ofDual)
    (g := g ∘ OrderDual.ofDual) (fun a => hμ0 _) (fun a => hf0 _) (fun a => hg0 _)
    hf.dual_left hg.dual_left
    (fun a b => (hμ (OrderDual.ofDual a) (OrderDual.ofDual b)).trans (le_of_eq (mul_comm _ _)))
  exact key

lemma chi_inter {G₁ G₂ : Finset (Finset N)} {A : Finset N} {e : N}
    (h₁ : chi e A G₁ G₁) (h₂ : chi e A G₂ G₂) : chi e A (G₁ ∩ G₂) (G₁ ∩ G₂) := by
  intro I hI hG
  rw [Finset.mem_inter] at hG ⊢
  exact ⟨h₁ I hI hG.1, h₂ I hI hG.2⟩

lemma chi_anti {G : Finset (Finset N)} {A B : Finset N} {e : N} (hAB : A ⊆ B)
    (h : chi e B G G) : chi e A G G :=
  fun I hI hG => h I (hI.trans hAB) hG

open Classical in
/-- selectability probability for a fixed family -/
noncomputable def selP (x : N → ℝ) (G : Finset (Finset N)) (e : N) : ℝ :=
  ∑ A : Finset N, activeProb x A * (if chi e A G G then 1 else 0)

open Classical in
lemma selP_eq (x : N → ℝ) (G : Finset (Finset N)) (e : N) :
    selP x G e = ∑ A : Finset N, ap x A * (if chi e A G G then 1 else 0) := by
  unfold selP
  simp_rw [activeProb_eq_ap]

open Classical in
lemma harris_sel (x : N → ℝ) (hx : ∀ e, 0 ≤ x e ∧ x e ≤ 1) (G₁ G₂ : Finset (Finset N)) (e : N) :
    selP x G₁ e * selP x G₂ e ≤ selP x (G₁ ∩ G₂) e := by
  have key := harris_general (ap x) (fun A => ap_nonneg x hx A)
    (fun A B => (ap_mul x A B).le)
    (fun A => if chi e A G₁ G₁ then (1 : ℝ) else 0)
    (fun A => if chi e A G₂ G₂ then (1 : ℝ) else 0)
    (fun A => by dsimp only; split_ifs <;> norm_num)
    (fun A => by dsimp only; split_ifs <;> norm_num)
    (fun A B hAB => by
      dsimp only
      by_cases hB : chi e B G₁ G₁
      · rw [if_pos hB, if_pos (chi_anti hAB hB)]
      · rw [if_neg hB]; split_ifs <;> norm_num)
    (fun A B hAB => by
      dsimp only
      by_cases hB : chi e B G₂ G₂
      · rw [if_pos hB, if_pos (chi_anti hAB hB)]
      · rw [if_neg hB]; split_ifs <;> norm_num)
  rw [ap_sum, one_mul] at key
  rw [selP_eq, selP_eq, selP_eq]
  refine key.trans ?_
  apply Finset.sum_le_sum
  intro A _
  have hA := ap_nonneg x hx A
  by_cases h1 : chi e A G₁ G₁
  · by_cases h2 : chi e A G₂ G₂
    · rw [if_pos h1, if_pos h2, if_pos (chi_inter h1 h2)]; simp
    · rw [if_pos h1, if_neg h2]; split_ifs <;> simp [hA]
  · rw [if_neg h1]; split_ifs <;> simp [hA]

/-- Definition 2.10: the law of `F_{π¹,x} ∩ F_{π²,x}` with independent draws. -/
noncomputable def combLaw {F₁ F₂ : Finset (Finset N)} (π₁ : GreedyOCRS F₁) (π₂ : GreedyOCRS F₂)
    (x : N → ℝ) : PMF (Finset (Finset N)) :=
  (π₁.law x).bind fun G₁ => (π₂.law x).map fun G₂ => G₁ ∩ G₂

/-- The combined greedy OCRS. -/
noncomputable def comb {F₁ F₂ : Finset (Finset N)} (π₁ : GreedyOCRS F₁) (π₂ : GreedyOCRS F₂) :
    GreedyOCRS (F₁ ∩ F₂) where
  law := combLaw π₁ π₂
  law_support := by
    intro x G hG
    rw [combLaw, PMF.mem_support_bind_iff] at hG
    obtain ⟨G₁, h1, hG⟩ := hG
    rw [PMF.support_map] at hG
    obtain ⟨G₂, h2, rfl⟩ := hG
    obtain ⟨d1, e1, s1⟩ := π₁.law_support x G₁ h1
    obtain ⟨d2, e2, s2⟩ := π₂.law_support x G₂ h2
    refine ⟨?_, Finset.mem_inter.mpr ⟨e1, e2⟩, Finset.inter_subset_inter s1 s2⟩
    intro I hI J hJ
    rw [Finset.mem_inter] at hI ⊢
    exact ⟨d1 I hI.1 J hJ, d2 I hI.2 J hJ⟩

lemma combLaw_toReal {F₁ F₂ : Finset (Finset N)} (π₁ : GreedyOCRS F₁) (π₂ : GreedyOCRS F₂)
    (x : N → ℝ) (G : Finset (Finset N)) :
    (combLaw π₁ π₂ x G).toReal = ∑ G₁, ∑ G₂, (π₁.law x G₁).toReal * (π₂.law x G₂).toReal *
      (if G₁ ∩ G₂ = G then 1 else 0) := by
  rw [combLaw, PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum (fun G₁ _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
      (PMF.apply_ne_top _ _))]
  apply Finset.sum_congr rfl
  intro G₁ _
  rw [ENNReal.toReal_mul, PMF.map_apply, tsum_fintype,
    ENNReal.toReal_sum (fun G₂ _ => by split_ifs <;> simp [PMF.apply_ne_top]),
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro G₂ _
  by_cases h : G₁ ∩ G₂ = G
  · rw [if_pos h.symm, if_pos h]; ring
  · rw [if_neg (Ne.symm h), if_neg h]; simp

lemma comb_sum (w₁ w₂ : Finset (Finset N) → ℝ) (φ : Finset (Finset N) → ℝ) :
    ∑ G, (∑ G₁, ∑ G₂, w₁ G₁ * w₂ G₂ * (if G₁ ∩ G₂ = G then (1 : ℝ) else 0)) * φ G =
      ∑ G₁, ∑ G₂, w₁ G₁ * w₂ G₂ * φ (G₁ ∩ G₂) := by
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro G₁ _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro G₂ _
  simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]

lemma selectProb_eq {F : Finset (Finset N)} (π : GreedyOCRS F) (x : N → ℝ) (e : N) :
    selectProb π x e = ∑ G, (π.law x G).toReal * selP x G e := rfl

lemma comb_selectable {F₁ F₂ : Finset (Finset N)} (P₁ P₂ : Set (N → ℝ))
    (hP₁ : P₁ ⊆ Set.Icc 0 1) (b c₁ c₂ : ℝ) (hb : b ∈ Set.Icc (0 : ℝ) 1)
    (hc₁ : c₁ ∈ Set.Icc (0 : ℝ) 1) (hc₂ : c₂ ∈ Set.Icc (0 : ℝ) 1)
    (π₁ : GreedyOCRS F₁) (π₂ : GreedyOCRS F₂)
    (h₁ : IsSelectable P₁ π₁ b c₁) (h₂ : IsSelectable P₂ π₂ b c₂) :
    IsSelectable (P₁ ∩ P₂) (comb π₁ π₂) b (c₁ * c₂) := by
  intro x hx e
  obtain ⟨y, ⟨hy1, hy2⟩, rfl⟩ := hx
  have hx1 : b • y ∈ b • P₁ := Set.smul_mem_smul_set hy1
  have hx2 : b • y ∈ b • P₂ := Set.smul_mem_smul_set hy2
  have hbd : ∀ e, 0 ≤ (b • y) e ∧ (b • y) e ≤ 1 := by
    intro e'
    have h := hP₁ hy1
    have h0 : 0 ≤ y e' := h.1 e'
    have h1 : y e' ≤ 1 := h.2 e'
    simp only [Pi.smul_apply, smul_eq_mul]
    exact ⟨mul_nonneg hb.1 h0, mul_le_one₀ hb.2 h0 h1⟩
  have s1 := h₁ (b • y) hx1 e
  have s2 := h₂ (b • y) hx2 e
  rw [selectProb_eq] at s1 s2
  rw [selectProb_eq]
  change c₁ * c₂ ≤ ∑ G, (combLaw π₁ π₂ (b • y) G).toReal * selP (b • y) G e
  simp_rw [combLaw_toReal]
  rw [comb_sum]
  calc c₁ * c₂
      ≤ (∑ G₁, (π₁.law (b • y) G₁).toReal * selP (b • y) G₁ e) *
          ∑ G₂, (π₂.law (b • y) G₂).toReal * selP (b • y) G₂ e :=
        mul_le_mul s1 s2 hc₂.1 (le_trans hc₁.1 s1)
    _ = ∑ G₁, ∑ G₂, ((π₁.law (b • y) G₁).toReal * selP (b • y) G₁ e) *
          ((π₂.law (b • y) G₂).toReal * selP (b • y) G₂ e) := Finset.sum_mul_sum _ _ _ _
    _ ≤ _ := by
        apply Finset.sum_le_sum
        intro G₁ _
        apply Finset.sum_le_sum
        intro G₂ _
        have hh := harris_sel (b • y) hbd G₁ G₂ e
        have hw : 0 ≤ (π₁.law (b • y) G₁).toReal * (π₂.law (b • y) G₂).toReal :=
          mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
        calc ((π₁.law (b • y) G₁).toReal * selP (b • y) G₁ e) *
              ((π₂.law (b • y) G₂).toReal * selP (b • y) G₂ e)
            = ((π₁.law (b • y) G₁).toReal * (π₂.law (b • y) G₂).toReal) *
                (selP (b • y) G₁ e * selP (b • y) G₂ e) := by ring
          _ ≤ ((π₁.law (b • y) G₁).toReal * (π₂.law (b • y) G₂).toReal) *
                selP (b • y) (G₁ ∩ G₂) e := mul_le_mul_of_nonneg_left hh hw


end MaxA3bCombine

open OnlineCRS.Combine

/-- **Lemma 2.11: the combination is `(b, c₁ · c₂)`-selectable.**
Feldman, Svensson, Zenklusen, *Online Contention Resolution Schemes*, arXiv:1508.00142v2, Lemma 2.11, p. 15: "Let `π¹` and `π²` be `(b, c₁)`-selectable and `(b, c₂)`-selectable
greedy OCRSs, respectively. The combination of `π¹` and `π²` is `(b, c₁ · c₂)`-selectable."

Let `F₁, F₂` be down-closed, `P₁, P₂` relaxations of `P_{F₁}, P_{F₂}`, `b, c₁, c₂ ∈ [0,1]`, and
`π₁, π₂` greedy OCRSs for `F₁, F₂` that are `(b, c₁)`-selectable for `P₁` and `(b, c₂)`-selectable
for `P₂`. Then `combine π₁ π₂` is `(b, c₁ c₂)`-selectable for `P₁ ∩ P₂`.

**Formalization Note.** `combine` draws the two families independently (Reading 3); polytopes are
generalized to subsets of the cube (Reading 4). -/
theorem solution {N : Type*} [Fintype N] [DecidableEq N]
    {F₁ F₂ : Finset (Finset N)} {P₁ P₂ : Set (N → ℝ)}
    (hF₁ : DownClosed F₁) (hF₂ : DownClosed F₂)
    (hP₁ : IsRelaxation F₁ P₁) (hP₂ : IsRelaxation F₂ P₂)
    {b c₁ c₂ : ℝ} (hb : b ∈ Set.Icc (0 : ℝ) 1)
    (hc₁ : c₁ ∈ Set.Icc (0 : ℝ) 1) (hc₂ : c₂ ∈ Set.Icc (0 : ℝ) 1)
    (π₁ : GreedyOCRS F₁) (π₂ : GreedyOCRS F₂)
    (h₁ : IsSelectable P₁ π₁ b c₁) (h₂ : IsSelectable P₂ π₂ b c₂) :
    IsSelectable (P₁ ∩ P₂) (combine π₁ π₂) b (c₁ * c₂) := by
  exact MaxA3bCombine.comb_selectable P₁ P₂ hP₁.1 b c₁ c₂ hb hc₁ hc₂ π₁ π₂ h₁ h₂

