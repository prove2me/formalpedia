-- Prove2me | Theorems.hex_32.hex_c9.Thm_DeBiasio2026_lemma_2_2
-- name    : DeBiasio2026.lemma_2_2
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T00:02:54.42241+00:00
-- url     : https://prove2.me/theorems/32c9ab02-b731-591e-bd53-0f6f4f6904d3
-- title:
--   Lemma 2.2: exchange lemma for two independent sets on the two sides of a cut
-- statement:
--   Let H have maximum degree at most k - 1 (k > 0), let A be a set of vertices, and let I1 in A and I2 in the complement of A be independent with k (|I1| + |I2|) <= |V| + 1. Then there is an independent set S with |S n A| = |I1| and |S n A^c| = |I2| that contains every vertex of I1 u I2 having no neighbour in I1 u I2.
-- source:
--   L. DeBiasio, A shortcut to the Hajnal-Szemeredi theorem, arXiv:2612.15724 (2026), Lemma 2.2

import Definitions.hex_c0.hex_df.Def_DeBiasio2026_Defs
import Mathlib

namespace DeBiasio2026

open Finset

theorem lemma_2_2 {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (k : ℕ) (hk : 0 < k) (hΔ : H.maxDegree ≤ k - 1)
    (A I₁ I₂ : Finset V) (h₁ : I₁ ⊆ A) (h₂ : I₂ ⊆ Aᶜ)
    (hi₁ : H.IsIndepSet (I₁ : Set V)) (hi₂ : H.IsIndepSet (I₂ : Set V))
    (hV : k * (I₁.card + I₂.card) ≤ Fintype.card V + 1) :
    ∃ S : Finset V, H.IsIndepSet (S : Set V) ∧ (S ∩ A).card = I₁.card ∧
      (S ∩ Aᶜ).card = I₂.card ∧
      ∀ v ∈ I₁ ∪ I₂, (∀ w ∈ I₁ ∪ I₂, ¬ H.Adj v w) → v ∈ S := by
  sorry

end DeBiasio2026
