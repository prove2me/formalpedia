-- Prove2me | solution 1 for FTQLPhases.proposition_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:51:51.464497+00:00
-- url     : https://prove2.me/submissions/8c6f1a4a-207e-4a99-9124-1b73aedfe6bc

import Mathlib
import Definitions.hex_10.hex_a3.Def_FTQLPhases_Basic

/-!
Coane, Gu, Kubica, arXiv:2609.39879v1, Proposition 1, p. 28 (Appendix B, Eqs. (B10)-(B11)).
Probability distributions on arbitrary index types (sums are `tsum`s of nonnegative summable
families); `V` is any type and the supports are finite subsets.
-/

open Matrix

open FTQLPhases

/-- Pointwise domination: if `A ⊆ g ∪ h`, then `A ∩ g ⊆ g` and `A \ (A ∩ g) ⊆ h`. -/
private lemma indicator_le {α β W : Type} [DecidableEq W] (pr₁ : α → ℝ) (pr₂ : β → ℝ)
    (h₁ : ∀ a, 0 ≤ pr₁ a) (h₂ : ∀ b, 0 ≤ pr₂ b) (g : α → Finset W) (h : β → Finset W)
    (A : Finset W) (p : α × β) :
    (if A ⊆ g p.1 ∪ h p.2 then pr₁ p.1 * pr₂ p.2 else 0) ≤
      ∑ B ∈ A.powerset, (if B ⊆ g p.1 then pr₁ p.1 else 0) *
        (if A \ B ⊆ h p.2 then pr₂ p.2 else 0) := by
  have hnn : ∀ B ∈ A.powerset, 0 ≤ (if B ⊆ g p.1 then pr₁ p.1 else 0) *
      (if A \ B ⊆ h p.2 then pr₂ p.2 else 0) := by
    intro B _
    apply mul_nonneg
    · split_ifs; exacts [h₁ _, le_rfl]
    · split_ifs; exacts [h₂ _, le_rfl]
  split_ifs with hA
  · have hB : A ∩ g p.1 ∈ A.powerset := Finset.mem_powerset.mpr Finset.inter_subset_left
    have hterm : (if A ∩ g p.1 ⊆ g p.1 then pr₁ p.1 else 0) *
        (if A \ (A ∩ g p.1) ⊆ h p.2 then pr₂ p.2 else 0) = pr₁ p.1 * pr₂ p.2 := by
      have c1 : A ∩ g p.1 ⊆ g p.1 := Finset.inter_subset_right
      have c2 : A \ (A ∩ g p.1) ⊆ h p.2 := by
        intro x hx
        rw [Finset.mem_sdiff, Finset.mem_inter] at hx
        have hxA := hx.1
        have hxg : x ∉ g p.1 := fun hg => hx.2 ⟨hxA, hg⟩
        have := hA hxA
        rw [Finset.mem_union] at this
        exact this.resolve_left hxg
      rw [if_pos c1, if_pos c2]
    rw [← hterm]
    exact Finset.single_le_sum hnn hB
  · exact Finset.sum_nonneg hnn

/-- **Proposition 1.** If the support distributions of `g(α)` under `pr₁` and of `h(β)` under
`pr₂` are `τ₁`- and `τ₂`-bounded, the composite distribution over `g(α) ∪ h(β)` is
`(τ₁ + τ₂)`-bounded. -/
theorem solution {α β W : Type} [DecidableEq W] (pr₁ : α → ℝ) (pr₂ : β → ℝ)
    (h₁ : ∀ a, 0 ≤ pr₁ a) (h₂ : ∀ b, 0 ≤ pr₂ b) (hs₁ : HasSum pr₁ 1) (hs₂ : HasSum pr₂ 1)
    (g : α → Finset W) (h : β → Finset W) (τ₁ τ₂ : ℝ)
    (hg : ∀ A : Finset W, (∑' a, if A ⊆ g a then pr₁ a else 0) ≤ τ₁ ^ A.card)
    (hh : ∀ A : Finset W, (∑' b, if A ⊆ h b then pr₂ b else 0) ≤ τ₂ ^ A.card) :
    ∀ A : Finset W,
      (∑' p : α × β, if A ⊆ g p.1 ∪ h p.2 then pr₁ p.1 * pr₂ p.2 else 0) ≤ (τ₁ + τ₂) ^ A.card := by
  intro A
  -- the indicator-weighted marginals
  set G : Finset W → α → ℝ := fun B a => if B ⊆ g a then pr₁ a else 0 with hG
  set H : Finset W → β → ℝ := fun C b => if C ⊆ h b then pr₂ b else 0 with hH
  have hG0 : ∀ B a, 0 ≤ G B a := by
    intro B a; simp only [hG]; split_ifs; exacts [h₁ a, le_rfl]
  have hH0 : ∀ C b, 0 ≤ H C b := by
    intro C b; simp only [hH]; split_ifs; exacts [h₂ b, le_rfl]
  have hGs : ∀ B, Summable (G B) := fun B =>
    Summable.of_nonneg_of_le (hG0 B) (fun a => by simp only [hG]; split_ifs; exacts [le_rfl, h₁ a])
      hs₁.summable
  have hHs : ∀ C, Summable (H C) := fun C =>
    Summable.of_nonneg_of_le (hH0 C) (fun b => by simp only [hH]; split_ifs; exacts [le_rfl, h₂ b])
      hs₂.summable
  have hprod : ∀ B C, Summable (fun p : α × β => G B p.1 * H C p.2) := fun B C =>
    Summable.mul_of_nonneg (hGs B) (hHs C) (fun a => hG0 B a) (fun b => hH0 C b)
  have hsumF : Summable (fun p : α × β =>
      ∑ B ∈ A.powerset, G B p.1 * H (A \ B) p.2) :=
    summable_sum (fun B _ => hprod B (A \ B))
  have hF0 : ∀ p : α × β, 0 ≤ (if A ⊆ g p.1 ∪ h p.2 then pr₁ p.1 * pr₂ p.2 else 0) := by
    intro p; split_ifs; exacts [mul_nonneg (h₁ _) (h₂ _), le_rfl]
  have hFle := indicator_le pr₁ pr₂ h₁ h₂ g h A
  have hFs : Summable (fun p : α × β => if A ⊆ g p.1 ∪ h p.2 then pr₁ p.1 * pr₂ p.2 else 0) :=
    Summable.of_nonneg_of_le hF0 hFle hsumF
  calc (∑' p : α × β, if A ⊆ g p.1 ∪ h p.2 then pr₁ p.1 * pr₂ p.2 else 0)
      ≤ ∑' p : α × β, ∑ B ∈ A.powerset, G B p.1 * H (A \ B) p.2 :=
        Summable.tsum_le_tsum hFle hFs hsumF
    _ = ∑ B ∈ A.powerset, ∑' p : α × β, G B p.1 * H (A \ B) p.2 :=
        Summable.tsum_finsetSum (fun B _ => hprod B (A \ B))
    _ = ∑ B ∈ A.powerset, (∑' a, G B a) * (∑' b, H (A \ B) b) := by
        refine Finset.sum_congr rfl (fun B _ => ?_)
        exact (Summable.tsum_mul_tsum (hGs B) (hHs (A \ B)) (hprod B (A \ B))).symm
    _ ≤ ∑ B ∈ A.powerset, τ₁ ^ B.card * τ₂ ^ (A.card - B.card) := by
        refine Finset.sum_le_sum (fun B hB => ?_)
        have hBA : B ⊆ A := Finset.mem_powerset.mp hB
        have hcard : (A \ B).card = A.card - B.card := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hBA]
        have e1 := hg B
        have e2 := hh (A \ B)
        rw [hcard] at e2
        apply mul_le_mul e1 e2 (tsum_nonneg (hH0 (A \ B)))
        exact le_trans (tsum_nonneg (hG0 B)) e1
    _ = (τ₁ + τ₂) ^ A.card := Finset.sum_pow_mul_eq_add_pow τ₁ τ₂ A
