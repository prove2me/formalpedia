-- Prove2me | solution 1 for Erdos1182.complete_not_isContained_compl_cyc
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:57:08.57823+00:00
-- url     : https://prove2.me/submissions/204819bf-cc47-4108-a581-da2c0bf88f42

import Mathlib
import Definitions.hex_23.hex_7f.Def_E1182_Basic

open Finset
open Erdos1182
theorem solution {n : ℕ} (hn : 2 ≤ n) :
    ¬ (⊤ : SimpleGraph (Fin n)).IsContained (cyc (2 * n - 1))ᶜ := by
  rintro ⟨g⟩
  have hadj : ∀ i j, i ≠ j → (g.toHom i) ≠ (g.toHom j) ∧ ¬ (cyc _).Adj (g.toHom i) (g.toHom j) :=
    fun i j hij => g.toHom.map_adj (by simpa using hij)
  -- `v ↦ ⌊v/2⌋` and `v ↦ ⌈v/2⌉` are injective on the image
  let h₁ : Fin n → Fin n := fun i => ⟨(g.toHom i).val / 2, by have := (g.toHom i).isLt; lia⟩
  let h₂ : Fin n → Fin n := fun i => ⟨((g.toHom i).val + 1) / 2, by
    have := (g.toHom i).isLt; lia⟩
  have inj₁ : Function.Injective h₁ := by
    intro i j hij
    by_contra hne
    obtain ⟨hne', hna⟩ := hadj i j hne
    simp only [h₁, Fin.mk.injEq] at hij
    have : (g.toHom i).val ≠ (g.toHom j).val := fun h => hne' (Fin.ext h)
    simp only [cyc] at hna
    omega
  have inj₂ : Function.Injective h₂ := by
    intro i j hij
    by_contra hne
    obtain ⟨hne', hna⟩ := hadj i j hne
    simp only [h₂, Fin.mk.injEq] at hij
    have : (g.toHom i).val ≠ (g.toHom j).val := fun h => hne' (Fin.ext h)
    simp only [cyc] at hna
    omega
  obtain ⟨i, hi⟩ := (Finite.injective_iff_surjective.mp inj₁) ⟨n - 1, by lia⟩
  obtain ⟨j, hj⟩ := (Finite.injective_iff_surjective.mp inj₂) ⟨0, by lia⟩
  simp only [h₁, h₂, Fin.mk.injEq] at hi hj
  have hij : i ≠ j := by
    rintro rfl; omega
  obtain ⟨-, hna⟩ := hadj i j hij
  have := (g.toHom i).isLt
  simp only [cyc] at hna
  omega
