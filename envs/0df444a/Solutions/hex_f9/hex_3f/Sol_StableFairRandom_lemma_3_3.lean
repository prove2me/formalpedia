-- Prove2me | solution 1 for StableFairRandom.lemma_3_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T18:31:06.045868+00:00
-- url     : https://prove2.me/submissions/289df693-f7ab-46a8-9eff-0ec6129c99f9

import Mathlib
import Definitions.hex_0c.hex_2b.Def_StableFairRandom_AlkanGale
open StableFairRandom ConstrainedTrading

theorem solution {A : Type*} [Fintype A] [DecidableEq A] (q : ℕ) (hq : 0 < q)
    (C : (A → ℝ) → A → ℝ) (hC : IsChoiceFunction C) (hcons : IsConsistentCF C)
    (hpers : IsPersistentCF C) (hbd : IsBoundedCF q C)
    (ζ : A → ℝ) (hζ : 0 ≤ ζ) (a : A) (hfix : C ζ = ζ) (hns : ¬ IsSatiated C ζ a) :
    ζ a < C (ζ ⊔ Pi.single a (q : ℝ)) a := by
  classical
  unfold IsSatiated at hns
  push Not at hns
  obtain ⟨x, hx, hxa⟩ := hns
  let ξ := ζ ⊔ Pi.single a (q : ℝ)
  let y := x ⊓ ξ
  have hzξ : ζ ≤ ξ := le_sup_left
  have hzy : ζ ≤ y := le_inf hx hzξ
  have hx0 := hζ.trans hx
  have hy0 := hζ.trans hzy
  have hξ0 := hζ.trans hzξ
  have hcy := hpers x y hx0 hy0 inf_le_left a
  have hxa' : C x a ≤ y a := by
    change C x a ≤ min (x a) (max (ζ a) ((Pi.single a (q : ℝ) : A → ℝ) a))
    simp only [Pi.single_eq_same]
    exact le_min ((hC x hx0).2 a) ((hbd x hx0 a).trans (le_max_right ..))
  change min (C x a) (y a) ≤ C y a at hcy
  rw [min_eq_left hxa'] at hcy
  by_contra! hn
  have hsmall : C ξ ≤ ζ := by
    intro b
    by_cases h : b = a
    · subst b
      exact hn
    · have hh := (hC ξ hξ0).2 b
      exact hh.trans (sup_le (le_refl _) (by simpa [Pi.single_eq_of_ne h] using hζ b))
  have hf : C ξ = ζ := (hcons ξ ζ hξ0 hζ hsmall hzξ).symm.trans hfix
  have he := hcons ξ y hξ0 hy0 (hf ▸ hzy) inf_le_right
  rw [he, hf] at hcy
  exact (not_lt_of_ge hcy) hxa
