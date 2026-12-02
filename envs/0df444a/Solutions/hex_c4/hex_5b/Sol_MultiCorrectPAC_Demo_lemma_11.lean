-- Prove2me | solution 1 for MultiCorrectPAC.Demo.lemma_11
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T02:33:27.629391+00:00
-- url     : https://prove2.me/submissions/d94d3dd8-a8bc-4091-a7f5-49e57a31d337

import Mathlib
import Definitions.hex_25.hex_3b.Def_MultiCorrectPAC_Demo_Hypotheses
import Definitions.hex_3e.hex_0a.Def_MultiCorrectPAC_Demo_Learning

section
open scoped ENNReal

namespace MultiCorrectPAC.Demo

namespace Dev.L11

theorem outer_add_compl {Y : Type*} (p : PMF Y) (A : Set Y) :
    p.toOuterMeasure A + p.toOuterMeasure Aᶜ = 1 := by
  classical
  rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, ← ENNReal.tsum_add, ← p.tsum_coe]
  congr 1
  funext y
  by_cases hy : y ∈ A <;> simp [Set.indicator, hy]

theorem key {Y : Type*} (ℓ : ℕ) (A : Finset Y) (p : PMF Y) (y₀ : Y) (hA : A.card ≤ ℓ)
    (hp : IsMostProbable p y₀) (hy : y₀ ∉ A) :
    1 ≤ ((ℓ : ℝ≥0∞) + 1) * p.toOuterMeasure (↑A : Set Y)ᶜ := by
  classical
  have h1 := outer_add_compl p (↑A : Set Y)
  have hA' : p.toOuterMeasure (↑A : Set Y) = ∑ a ∈ A, p a := PMF.toOuterMeasure_apply_finset p A
  have h2 : p.toOuterMeasure (↑A : Set Y) ≤ ℓ * p y₀ := by
    rw [hA']
    calc ∑ a ∈ A, p a ≤ ∑ a ∈ A, p y₀ := Finset.sum_le_sum fun a _ => hp a
      _ = A.card * p y₀ := by simp
      _ ≤ ℓ * p y₀ := by gcongr
  have h3 : p y₀ ≤ p.toOuterMeasure (↑A : Set Y)ᶜ := by
    rw [PMF.toOuterMeasure_apply]
    calc p y₀ = (↑A : Set Y)ᶜ.indicator p y₀ := by simp [Set.indicator, hy]
      _ ≤ _ := ENNReal.le_tsum y₀
  calc (1 : ℝ≥0∞) = _ := h1.symm
    _ ≤ ℓ * p y₀ + p.toOuterMeasure (↑A : Set Y)ᶜ := by gcongr
    _ ≤ ℓ * p.toOuterMeasure (↑A : Set Y)ᶜ + p.toOuterMeasure (↑A : Set Y)ᶜ := by gcongr
    _ = _ := by ring

theorem part1 {Y : Type*} (ℓ : ℕ) (A : Finset Y) (p : PMF Y) (y₀ : Y) (hA : A.card ≤ ℓ)
    (hp : IsMostProbable p y₀) (hy : y₀ ∉ A) :
    ENNReal.ofReal (1 / ((ℓ : ℝ) + 1)) ≤ p.toOuterMeasure (↑A : Set Y)ᶜ := by
  have := key ℓ A p y₀ hA hp hy
  have e : ENNReal.ofReal (1 / ((ℓ : ℝ) + 1)) = ((ℓ : ℝ≥0∞) + 1)⁻¹ := by
    rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity)]
    congr 1
    rw [ENNReal.ofReal_add (by positivity) (by norm_num)]
    simp
  rw [e]
  have hne0 : ((ℓ : ℝ≥0∞) + 1) ≠ 0 := by simp
  have hnet : ((ℓ : ℝ≥0∞) + 1) ≠ ⊤ := by simp
  calc ((ℓ : ℝ≥0∞) + 1)⁻¹ = ((ℓ : ℝ≥0∞) + 1)⁻¹ * 1 := by simp
    _ ≤ ((ℓ : ℝ≥0∞) + 1)⁻¹ * (((ℓ : ℝ≥0∞) + 1) * p.toOuterMeasure (↑A : Set Y)ᶜ) := by gcongr
    _ = _ := by rw [← mul_assoc, ENNReal.inv_mul_cancel hne0 hnet, one_mul]


theorem part2 {X Y : Type*} (ℓ : ℕ) (P : PMF X) (h : Hyp X Y) (p : X → PMF Y) (g : X → Y)
    (hh : ∀ x A, h x = some A → InA ℓ A) (hg : ∀ x, IsMostProbable (p x) (g x)) :
    predLoss P h g ≤ ((ℓ : ℝ≥0∞) + 1) * randLoss P h p := by
  classical
  unfold predLoss randLoss
  rw [PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun x => ?_
  by_cases hx : IsInvalid h x (g x)
  · obtain ⟨A, hxA, hgA⟩ := hx
    have hmem : x ∈ {x | IsInvalid h x (g x)} := (⟨A, hxA, hgA⟩ : IsInvalid h x (g x))
    rw [Set.indicator_of_mem (s := {x | IsInvalid h x (g x)}) hmem]
    simp only [hxA]
    have hk := key ℓ A (p x) (g x) (hh x A hxA).2 (hg x) hgA
    have h1 := outer_add_compl (p x) (↑A : Set Y)
    have hne : (p x).toOuterMeasure (↑A : Set Y) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (h1 ▸ le_self_add)
    have hsub : 1 - (p x).toOuterMeasure (↑A : Set Y) = (p x).toOuterMeasure (↑A : Set Y)ᶜ := by
      conv_lhs => rw [← h1]
      exact ENNReal.add_sub_cancel_left hne
    rw [hsub]
    calc P x = P x * 1 := by simp
      _ ≤ P x * (((ℓ : ℝ≥0∞) + 1) * (p x).toOuterMeasure (↑A : Set Y)ᶜ) := by gcongr
      _ = _ := by ring
  · rw [Set.indicator_of_notMem (s := {x | IsInvalid h x (g x)}) hx]; exact zero_le

theorem ncard_eq {T : ℕ} (q : Fin T → Prop) [DecidablePred q] :
    {j | q j}.ncard = (Finset.univ.filter q).card := by
  rw [← Set.ncard_coe_finset]; congr; ext; simp

open Classical in
theorem count {Y : Type*} (T ℓ : ℕ) (A : Finset Y) (hA : A.card ≤ ℓ) (votes : Fin T → Y) (gx : Y)
    (hg : IsPlurality votes gx) (hgA : gx ∉ A) :
    T ≤ (ℓ + 1) * (Finset.univ.filter (fun j => votes j ∉ A)).card := by
  classical
  set c := (Finset.univ.filter (fun j => votes j = gx)).card with hc
  have hplur : ∀ y', (Finset.univ.filter (fun j => votes j = y')).card ≤ c := by
    intro y'
    have := hg y'
    rwa [ncard_eq (fun j => votes j = y'), ncard_eq (fun j => votes j = gx)] at this
  have hvalid : (Finset.univ.filter (fun j => votes j ∈ A)).card ≤ ℓ * c := by
    rw [Finset.card_eq_sum_card_fiberwise (f := votes) (t := A) (by intro j hj; simpa using hj)]
    calc _ ≤ ∑ b ∈ A, c := by
          refine Finset.sum_le_sum fun b _ => ?_
          refine le_trans (Finset.card_le_card ?_) (hplur b)
          intro j hj; simp at hj ⊢; exact hj.2
      _ = A.card * c := by simp
      _ ≤ ℓ * c := by gcongr
  have hinv : c ≤ (Finset.univ.filter (fun j => votes j ∉ A)).card := by
    apply Finset.card_le_card
    intro j hj; simp at hj ⊢; rw [hj]; exact hgA
  have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin T)))
    (fun j => votes j ∈ A)
  simp only [Finset.card_univ, Fintype.card_fin] at htot
  nlinarith

theorem part3a {X Y : Type*} (ℓ : ℕ) (h : Hyp X Y) (T : ℕ) (votes : Fin T → X → Y) (g : X → Y)
    (hh : ∀ x A, h x = some A → InA ℓ A) (hg : ∀ x, IsPlurality (fun j => votes j x) (g x))
    (x : X) (hx : IsInvalid h x (g x)) :
    T ≤ (ℓ + 1) * {j | IsInvalid h x (votes j x)}.ncard := by
  classical
  obtain ⟨A, hxA, hgA⟩ := hx
  have hset : {j | IsInvalid h x (votes j x)} = {j | votes j x ∉ A} := by
    ext j; simp [IsInvalid, hxA]
  rw [hset, ncard_eq (fun j => votes j x ∉ A)]
  exact count T ℓ A (hh x A hxA).2 (fun j => votes j x) (g x) (hg x) hgA

theorem part3b {X Y : Type*} (ℓ : ℕ) (P : PMF X) (h : Hyp X Y) (T : ℕ) (hT : 0 < T)
    (votes : Fin T → X → Y) (g : X → Y)
    (hh : ∀ x A, h x = some A → InA ℓ A) (hg : ∀ x, IsPlurality (fun j => votes j x) (g x)) :
    predLoss P h g ≤ ((ℓ : ℝ≥0∞) + 1) / (T : ℝ≥0∞) * ∑ j, predLoss P h (votes j) := by
  classical
  unfold predLoss
  simp only [PMF.toOuterMeasure_apply]
  rw [← Summable.tsum_finsetSum (fun j _ => ENNReal.summable), ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun x => ?_
  have hsum : ∑ j, ({x | IsInvalid h x (votes j x)} : Set X).indicator (⇑P) x =
      ((Finset.univ.filter (fun j => IsInvalid h x (votes j x))).card : ℝ≥0∞) * P x := by
    simp [Set.indicator_apply, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul]
  rw [hsum]
  by_cases hx : IsInvalid h x (g x)
  · have hmem : x ∈ {x | IsInvalid h x (g x)} := hx
    rw [Set.indicator_of_mem (s := {x | IsInvalid h x (g x)}) hmem]
    have h3 := part3a ℓ h T votes g hh hg x hx
    rw [ncard_eq (fun j => IsInvalid h x (votes j x))] at h3
    set n := (Finset.univ.filter (fun j => IsInvalid h x (votes j x))).card
    have hle : (T : ℝ≥0∞) ≤ ((ℓ : ℝ≥0∞) + 1) * n := by exact_mod_cast h3
    have hT0 : (T : ℝ≥0∞) ≠ 0 := by exact_mod_cast hT.ne'
    have hTt : (T : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top T
    have h1 : 1 ≤ ((ℓ : ℝ≥0∞) + 1) * n / T := by
      rw [ENNReal.le_div_iff_mul_le (Or.inl hT0) (Or.inl hTt)]; simpa using hle
    calc P x = 1 * P x := by simp
      _ ≤ (((ℓ : ℝ≥0∞) + 1) * n / T) * P x := by gcongr
      _ = _ := by simp only [div_eq_mul_inv]; ring
  · rw [Set.indicator_of_notMem (s := {x | IsInvalid h x (g x)}) hx]; exact zero_le

end Dev.L11

theorem chk_lemma_11 (ℓ : ℕ) (hℓ : 1 ≤ ℓ) {X Y : Type*} [Countable X] [Nonempty X] [Countable Y]
    [Nonempty Y] :
    (∀ (A : Finset Y) (p : PMF Y) (y₀ : Y), A.card ≤ ℓ → IsMostProbable p y₀ → y₀ ∉ A →
      ENNReal.ofReal (1 / ((ℓ : ℝ) + 1)) ≤ p.toOuterMeasure (↑A : Set Y)ᶜ) ∧
    (∀ (P : PMF X) (h : Hyp X Y) (p : X → PMF Y) (g : X → Y),
      (∀ x A, h x = some A → InA ℓ A) → SupportedIn P h →
      (∀ x, IsMostProbable (p x) (g x)) →
        predLoss P h g ≤ ((ℓ : ℝ≥0∞) + 1) * randLoss P h p) ∧
    (∀ (P : PMF X) (h : Hyp X Y) (T : ℕ) (votes : Fin T → X → Y) (g : X → Y), 0 < T →
      (∀ x A, h x = some A → InA ℓ A) → SupportedIn P h →
      (∀ x, IsPlurality (fun j => votes j x) (g x)) →
        (∀ x, IsInvalid h x (g x) →
          (T : ℝ) / ((ℓ : ℝ) + 1) ≤ ({j | IsInvalid h x (votes j x)}.ncard : ℝ)) ∧
        predLoss P h g ≤ ((ℓ : ℝ≥0∞) + 1) / (T : ℝ≥0∞) * ∑ j, predLoss P h (votes j)) := by
  refine ⟨fun A p y₀ hA hp hy => Dev.L11.part1 ℓ A p y₀ hA hp hy, ?_, ?_⟩
  · intro P h p g hh _ hg
    exact Dev.L11.part2 ℓ P h p g hh hg
  · intro P h T votes g hT hh _ hg
    refine ⟨fun x hx => ?_, Dev.L11.part3b ℓ P h T hT votes g hh hg⟩
    have h3 := Dev.L11.part3a ℓ h T votes g hh hg x hx
    rw [div_le_iff₀ (by positivity)]
    have : (T : ℝ) ≤ ((ℓ : ℝ) + 1) * ({j | IsInvalid h x (votes j x)}.ncard : ℝ) := by
      exact_mod_cast h3
    linarith

end MultiCorrectPAC.Demo
end

theorem solution : type_of% @MultiCorrectPAC.Demo.chk_lemma_11 := @MultiCorrectPAC.Demo.chk_lemma_11
