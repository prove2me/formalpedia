-- Prove2me | Theorems.hex_18.hex_93.Thm_RobustLindbladLearn_lemma_4_3
-- name    : RobustLindbladLearn.lemma_4_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:34:56.389432+00:00
-- url     : https://prove2.me/theorems/1893fd28-9b21-5e8e-b36e-996854893704
-- title:
--   Lemma 4.3 — support decomposition of (L†)^m(Q) with total weight ≤ ‖Q‖₂(αk)^m (m−1+κ)!/(κ−1)!
-- statement:
--   Lemma 4.3 (Support Decomposition), arXiv:2606.23652v2, p. 28. Let L = Σ_{|e| ≤ k} L_e be a sum of superoperators L_e supported on e whose adjoints annihilate the identity (in particular any local-positive k-local decomposition), α = max_u Σ_{e ∋ u} ‖L_e†‖_{2→2}. For q ≥ 1, an operator Q supported on at most q sites, κ = ⌈q/k⌉ and every m ≥ 0, there is a decomposition Q_m = (L†)^m(Q) = Σ_{A ⊆ [n]} Q_{m,A} with supp Q_{m,A} ⊆ A, Q_{m,A} = 0 unless |A| ≤ q + (k − 1)m, and (34) Σ_A ‖Q_{m,A}‖₂ ≤ ‖Q‖₂ (αk)^m (m − 1 + κ)!/(κ − 1)!.
--
--   Differences from the source:
--   - encoding: Pauli strings in {I,X,Y,Z}^{⊗n} on (C²)^{⊗n}, superoperators on M_{2^n} → the published labels Pauli n = Fin n → Fin 4 (0 = I, 1 = X, 2 = Y, 3 = Z) on the basis Fin n → Bool, superoperators as published Super matrices; a Pauli string on a region R is the n-qubit string supported in R; reason: same objects; every statement is invariant under this representation
--   - generalization: L with a local-positive k-local decomposition → any sum L = Σ_{|e|≤k} L_e of superoperators supported on e whose adjoints annihilate the identity; reason: the proof uses only support, identity-annihilation and the norms (p. 27, before Lemma 4.1); specializes to local-positive decompositions
--   - encoding: κ = ⌈q/k⌉, (m − 1 + κ)! → (q + k − 1)/k (natural division) and (m + κ − 1)!; reason: equal values for k ≥ 1, κ ≥ 1
-- source:
--   Möbus, Bergamaschi, Stilck França, Rouzé, Robust Structure Learning of k-local Lindbladians, arXiv:2606.23652v2, Lemma 4.3, p. 28

import Mathlib
import Definitions.hex_9b.hex_ec.Def_RobustLindbladLearn_Generator

set_option autoImplicit false
open scoped BigOperators Matrix ComplexOrder Classical

namespace RobustLindbladLearn

open LindbladTolerant.Testing

/-- Lemma 4.3 (Support Decomposition), arXiv:2606.23652v2, p. 28. Let `L = Σ_{|e| ≤ k} L_e` be a
sum of superoperators `L_e` supported on `e` whose adjoints annihilate the identity (in particular
any local-positive `k`-local decomposition), `α = max_u Σ_{e ∋ u} ‖L_e†‖_{2→2}`. For `q ≥ 1`, an
operator `Q` supported on at most `q` sites, `κ = ⌈q/k⌉` and every `m ≥ 0`, there is a
decomposition `Q_m = (L†)^m(Q) = Σ_{A ⊆ [n]} Q_{m,A}` with `supp Q_{m,A} ⊆ A`, `Q_{m,A} = 0` unless
`|A| ≤ q + (k − 1)m`, and (34) `Σ_A ‖Q_{m,A}‖₂ ≤ ‖Q‖₂ (αk)^m (m − 1 + κ)!/(κ − 1)!`. -/
theorem lemma_4_3 (n k : ℕ) (hk : 1 ≤ k) (K : Finset (Fin n) → SOp n)
    (hK : ∀ e ∈ regions n k, SupOpOn e (K e) ∧ app (adjHS (K e)) 1 = 0)
    (q : ℕ) (hq : 1 ≤ q) (A : Finset (Fin n)) (hA : A.card ≤ q) (Q : MOp n) (hQ : SuppOn A Q)
    (m : ℕ) :
    ∃ Qm : Finset (Fin n) → MOp n,
      app ((adjHS (∑ e ∈ regions n k, K e)) ^ m) Q = ∑ B : Finset (Fin n), Qm B ∧
      (∀ B, SuppOn B (Qm B)) ∧ (∀ B, Qm B ≠ 0 → B.card ≤ q + (k - 1) * m) ∧
      ∑ B : Finset (Fin n), hsNorm (Qm B) ≤ hsNorm Q *
        ((⨆ u : Fin n, ∑ e ∈ (regions n k).filter (fun e => u ∈ e), norm22 (adjHS (K e))) * k) ^ m *
        ((Nat.factorial (m + (q + k - 1) / k - 1) : ℝ) /
          (Nat.factorial ((q + k - 1) / k - 1) : ℝ)) := by sorry

end RobustLindbladLearn
