-- Prove2me | solution 1 for XOSMax.Supplement.lemma_14
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T01:53:18.770582+00:00
-- url     : https://prove2.me/submissions/aad6b9de-1754-4fae-98ee-a08fb1a243b4

import Mathlib
import Definitions.hex_d5.hex_66.Def_XOSMax_Represents
import Definitions.hex_f0.hex_4b.Def_XOSMax_IsMaximizerApprox
import Definitions.hex_4a.hex_c9.Def_XOSMax_cliqueWrt
import Definitions.hex_ae.hex_ba.Def_XOSMax_Supplement_ConditionStar

open XOSMax
open XOSMax.Supplement

open XOSMax

/-- **Lemma 14.** Under condition `(∗)`, an inclusion-wise maximal clique maximizes `f`
(Filmus, Kawase, Kobayashi & Yamaguchi, arXiv:1811.09045v3, Lemma 14, p.9).

**Formalization Note** The §2 standing hypothesis `f({v}) > 0` is explicit. Cliques and `(∗)` are
relative to the chosen representation `w`. Maximality forbids strict containment in any other
clique of that representation, and exact maximization is a `1`-maximizer. -/
theorem solution {E : Type} [Fintype E] [DecidableEq E] [Nonempty E] {k : ℕ}
    (w : Fin k → E → ℝ) (f : Finset E → ℝ) (hrep : Represents w f)
    (hstar : ConditionStar w f) (hpos : ∀ v : E, 0 < f {v}) :
    ∃ i : Fin k,
      (∀ j : Fin k, ¬ cliqueWrt Finset.univ w f i ⊂ cliqueWrt Finset.univ w f j) ∧
      IsMaximizerApprox Finset.univ 1 f (cliqueWrt Finset.univ w f i) := by
        classical
        have hA : ∀ j v, w j v ≤ f {v} := by
          intro j v
          have := (hrep {v}).2 ⟨j, rfl⟩
          simpa using this
        let S : Fin k → ℝ := fun j => ∑ v ∈ cliqueWrt Finset.univ w f j, f {v}
        have hB : ∀ X : Finset E, ∀ j, ∑ v ∈ X, w j v ≤ S j := by
          intro X j
          have h1 : ∑ v ∈ X, w j v ≤ ∑ v ∈ X, (if w j v = f {v} then f {v} else 0) := by
            apply Finset.sum_le_sum
            intro v _
            rcases hstar v j with h | h
            · simp [h]
            · split_ifs with h' <;> [exact h'.le; exact h]
          have h2 : ∑ v ∈ X, (if w j v = f {v} then f {v} else 0)
              ≤ ∑ v, (if w j v = f {v} then f {v} else 0) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            intro v _ _
            split_ifs
            · exact (hpos v).le
            · exact le_refl _
          have h3 : ∑ v, (if w j v = f {v} then f {v} else 0) = S j := by
            simp only [S, cliqueWrt]
            rw [Finset.sum_filter]
          linarith
        have hk : (Finset.univ : Finset (Fin k)).Nonempty := by
          obtain ⟨j, _⟩ := (hrep ∅).1
          exact ⟨j, Finset.mem_univ _⟩
        obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ S hk
        have hC : ∀ X : Finset E, f X ≤ S i := by
          intro X
          obtain ⟨j, hj⟩ := (hrep X).1
          have := hB X j
          have := hi j (Finset.mem_univ _)
          simp only at hj
          linarith
        have hD : S i ≤ f (cliqueWrt Finset.univ w f i) := by
          have := (hrep (cliqueWrt Finset.univ w f i)).2 ⟨i, rfl⟩
          have heq : ∑ v ∈ cliqueWrt Finset.univ w f i, w i v = S i := by
            apply Finset.sum_congr rfl
            intro v hv
            simp only [cliqueWrt, Finset.mem_filter] at hv
            exact hv.2
          simp only at this
          linarith
        refine ⟨i, ?_, Finset.subset_univ _, ?_⟩
        · intro j hij
          have hsub := hij.1
          have hne : (cliqueWrt Finset.univ w f j \ cliqueWrt Finset.univ w f i).Nonempty :=
            Finset.sdiff_nonempty.2 hij.2
          have hsum := Finset.sum_sdiff (f := fun v => f {v}) hsub
          have hp : 0 < ∑ v ∈ cliqueWrt Finset.univ w f j \ cliqueWrt Finset.univ w f i, f {v} :=
            Finset.sum_pos (fun v _ => hpos v) hne
          have := hi j (Finset.mem_univ _)
          simp only [S] at this
          linarith
        · intro X _
          have := hC X
          simp only [div_one, one_mul]
          linarith
