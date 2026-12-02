-- Prove2me | solution 2 for OnlineCRS.Combine.lemma_2_11_combination_selectable
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:01:29.935255+00:00
-- url     : https://prove2.me/submissions/4683d8d6-3429-4f0f-a762-aadcc9e216a7

import Mathlib
import Definitions.hex_56.hex_10.Def_OnlineCRS_Combine_DownClosed
import Definitions.hex_15.hex_77.Def_OnlineCRS_Combine_IsRelaxation
import Definitions.hex_41.hex_ec.Def_OnlineCRS_Combine_GreedyOCRS
import Definitions.hex_dc.hex_75.Def_OnlineCRS_Combine_IsSelectable
import Definitions.hex_f4.hex_2b.Def_OnlineCRS_Combine_combine
import Theorems.hex_c7.hex_e7.Thm_OnlineCRS_Combine_chi_inter_product_bound
set_option autoImplicit false
open OnlineCRS.Combine
open scoped Pointwise

private lemma pmf_bind_average {α β : Type*} [Fintype α] [Fintype β]
    (p : PMF α) (f : α → PMF β) (g : β → ℝ) :
    (∑ b, ((p.bind f) b).toReal * g b) =
      ∑ a, (p a).toReal * ∑ b, ((f a) b).toReal * g b := by
  classical
  have he (b : β) : ((p.bind f) b).toReal =
      ∑ a, (p a).toReal * ((f a) b).toReal := by
    rw [PMF.bind_apply, tsum_fintype,
      ENNReal.toReal_sum (fun a _ => ENNReal.mul_ne_top (p.apply_ne_top a) ((f a).apply_ne_top b))]
    simp only [ENNReal.toReal_mul]
  simp_rw [he, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum, mul_assoc]

private lemma pmf_map_average {α β : Type*} [Fintype α] [Fintype β]
    (p : PMF α) (f : α → β) (g : β → ℝ) :
    (∑ b, ((p.map f) b).toReal * g b) = ∑ a, (p a).toReal * g (f a) := by
  classical
  rw [PMF.map, pmf_bind_average]
  simp [PMF.pure_apply, apply_ite ENNReal.toReal, ite_mul]

private lemma selection_product_le {N : Type*} [Fintype N] [DecidableEq N]
    {F₁ F₂ : Finset (Finset N)} (π₁ : GreedyOCRS F₁) (π₂ : GreedyOCRS F₂)
    {x : N → ℝ} (hx : x ∈ Set.Icc (0 : N → ℝ) 1) (e : N) :
    selectProb π₁ x e * selectProb π₂ x e ≤ selectProb (combine π₁ π₂) x e := by
  classical
  let S : Finset (Finset N) → ℝ := fun G =>
    ∑ A : Finset N, activeProb x A * if chi e A G G then 1 else 0
  change (∑ G, ((π₁.law x) G).toReal * S G) *
      (∑ G, ((π₂.law x) G).toReal * S G) ≤
      ∑ G, (((π₁.law x).bind fun G₁ => (π₂.law x).map fun G₂ => G₁ ∩ G₂) G).toReal * S G
  rw [pmf_bind_average]
  simp_rw [pmf_map_average]
  rw [Finset.sum_mul_sum]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro G₁ _
  apply Finset.sum_le_sum
  intro G₂ _
  calc
    (((π₁.law x) G₁).toReal * S G₁) * (((π₂.law x) G₂).toReal * S G₂) =
        ((π₁.law x) G₁).toReal * (((π₂.law x) G₂).toReal * (S G₁ * S G₂)) := by ring
    _ ≤ ((π₁.law x) G₁).toReal * (((π₂.law x) G₂).toReal * S (G₁ ∩ G₂)) := by
      apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
      apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
      exact OnlineCRS.Combine.chi_inter_product_bound hx G₁ G₂ e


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
  intro x hx e
  obtain ⟨y, hy, rfl⟩ := hx
  have hy₁ : y ∈ P₁ := hy.1
  have hy₂ : y ∈ P₂ := hy.2
  have hx₁ : b • y ∈ b • P₁ := ⟨y, hy₁, rfl⟩
  have hx₂ : b • y ∈ b • P₂ := ⟨y, hy₂, rfl⟩
  have hycube := hP₁.1 hy₁
  have hxcube : b • y ∈ Set.Icc (0 : N → ℝ) 1 := by
    constructor
    · intro a
      exact mul_nonneg hb.1 (hycube.1 a)
    · intro a
      change b * y a ≤ 1
      have hya : y a ≤ (1 : ℝ) := hycube.2 a
      calc
        b * y a ≤ b * 1 := mul_le_mul_of_nonneg_left hya hb.1
        _ ≤ 1 := by simpa only [mul_one] using hb.2
  have h₁' := h₁ (b • y) hx₁ e
  have h₂' := h₂ (b • y) hx₂ e
  exact (mul_le_mul h₁' h₂' hc₂.1 (hc₁.1.trans h₁')).trans
    (selection_product_le π₁ π₂ hxcube e)

