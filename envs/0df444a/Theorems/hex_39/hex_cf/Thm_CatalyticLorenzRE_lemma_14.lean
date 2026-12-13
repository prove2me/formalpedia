-- Prove2me | Theorems.hex_39.hex_cf.Thm_CatalyticLorenzRE_lemma_14
-- name    : CatalyticLorenzRE.lemma_14
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:18:45.393158+00:00
-- url     : https://prove2.me/theorems/39cf99ed-8dca-557e-a8be-0b77a777871e
-- title:
--   Lemma 14 — expansibility on uniform distributions ⇔ 𝔻((1,0)‖(t,1−t)) = −log₂ t; dyadic dimensions suffice
-- statement:
--   **Lemma 14.** Let $\mathbb D$ be a real-valued classical divergence, monotone under the classical Lorenz order (across alphabet sizes, on finite classical pairs), with $\mathbb D(1\|1)=0$, and $\mathbb H(p)=\log_2d-\mathbb D(p\|u_d)$. Then expansibility on uniform distributions ($\mathbb H(u_k\oplus0_m)=\mathbb H(u_k)$, $k\ge1$, $m\ge0$) holds iff $\mathbb D((1,0)\|(t,1-t))=-\log_2t$ for all $0<t\le1$ (C.1); and expansibility for embeddings into dimensions $2^n$ ($\mathbb H(u_k\oplus0_{2^n-k})=\mathbb H(u_k)$ for $1\le k\le2^n$) already implies (C.1). No continuity is assumed.
--
--   Differences from the source:
--   - encoding: classical pair X = (p,q) on a finite alphabet, identified with the diagonal pair (p. 4); classical restriction → `CPair` on `Fin n` with the diagonal embedding `CPair.toPair`; `restr D X = D (diag p, diag q)`; "finite classical" = `CPair.IsFin` (p, q ∈ Prob(n), supp p ⊆ supp q); reason: the paper's identification of classical pairs with diagonal pairs; every finite alphabet is some Fin n
--   - encoding: (29) for all k, m ∈ ℕ → k ⩾ 1, m ⩾ 0 (`ExpansibleUnif`, with `Fin.append` for u_k ⊕ 0_m); reason: u_k is defined only for k ⩾ 1; m = 0 is trivial
--   - encoding: classical Lorenz-monotone divergence → `ClassLorenzMono`: the guessing order (2) of the diagonal pairs, across alphabet sizes, on finite classical pairs; reason: the classical Lorenz order is ≻_L restricted to classical pairs
-- source:
--   Gour, A Single Physical Principle Determines Quantum Relative Entropy, arXiv:2607.01712v4, Lemma 14, p. 16

import Mathlib
import Definitions.hex_d2.hex_be.Def_CatalyticLorenzRE_Pairs
import Definitions.hex_2a.hex_0a.Def_CatalyticLorenzRE_Functionals

open Matrix MeasureTheory
open scoped ComplexOrder

namespace CatalyticLorenzRE

/-- **Lemma 14** (Elementary consequence of expansibility; arXiv:2607.01712v4, Lemma 14 and (C.1),
p. 16). Let `𝔻` be a classical Lorenz-monotone divergence with `𝔻(1‖1) = 0` and associated entropy
`ℍ` (27). Expansibility on uniform distributions is equivalent to
`𝔻((1,0)‖(t,1-t)) = -log₂ t` for `0 < t ⩽ 1`, and expansibility for embeddings into dimensions
`d = 2ⁿ` already implies it. No continuity is assumed. -/
theorem lemma_14 (D : CPair → ℝ) (hmono : ClassLorenzMono D) (hnorm : D CPair.one = 0) :
    (ExpansibleUnif D ↔ ∀ t : ℝ, 0 < t → t ≤ 1 → D (CPair.binary t) = -Real.logb 2 t) ∧
    ((∀ n k : ℕ, 1 ≤ k → k ≤ 2 ^ n →
        assocEntropy D (k + (2 ^ n - k))
            (Fin.append (unif k) (fun _ : Fin (2 ^ n - k) => (0 : ℝ))) =
          assocEntropy D k (unif k)) →
      ∀ t : ℝ, 0 < t → t ≤ 1 → D (CPair.binary t) = -Real.logb 2 t) := by sorry

end CatalyticLorenzRE
