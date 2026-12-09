-- Prove2me | Theorems.hex_17.hex_b5.Thm_Hsu2026_lemma2
-- name    : Hsu2026.lemma2
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T08:19:23.504898+00:00
-- url     : https://prove2.me/theorems/17b5ca44-8af1-5780-85b3-ad6f442ab4b8
-- title:
--   Lemma 2: uniform positive overlap
-- statement:
--   If mu -> P_mu is continuous on the probability simplex and its image K_P is cross-Sarymsakov, there is a > 0 such that every two rows of any two products of n - 1 matrices from K_P have common mass at least a; in particular this holds for the nonlinear products Q^(n-1)_mu, Q^(n-1)_nu.
-- source:
--   S.-P. Hsu, Cross-Sarymsakov Conditions for Ergodicity of Nonlinear Markov Chains, arXiv:2612.09423v1 (2026), Lemma 2, (23)

import Definitions.hex_66.hex_de.Def_Hsu2026_Defs
import Mathlib

namespace Hsu2026

theorem lemma2 {n : ℕ} (hn : 2 ≤ n) (P : (Fin n → ℝ) → Mat n)
    (hcont : ContinuousOn P {μ | IsProbRow μ})
    (hK : IsCrossSarymsakov (P '' {μ | IsProbRow μ})) :
    ∃ a > 0,
      (∀ As Bs : Fin (n - 1) → Mat n, (∀ t, As t ∈ P '' {μ | IsProbRow μ}) →
        (∀ t, Bs t ∈ P '' {μ | IsProbRow μ}) →
        ∀ i j, a ≤ overlap ((List.ofFn As).prod i) ((List.ofFn Bs).prod j)) ∧
      ∀ μ ν, IsProbRow μ → IsProbRow ν → ∀ i j,
        a ≤ overlap (prodSeq P (n - 1) μ i) (prodSeq P (n - 1) ν j) := by sorry

end Hsu2026
