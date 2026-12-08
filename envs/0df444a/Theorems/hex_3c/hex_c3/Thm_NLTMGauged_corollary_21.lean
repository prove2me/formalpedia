-- Prove2me | Theorems.hex_3c.hex_c3.Thm_NLTMGauged_corollary_21
-- name    : NLTMGauged.corollary_21
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:25:17.756939+00:00
-- url     : https://prove2.me/theorems/3cc3688a-660e-5d29-8d8d-9bd41701c786
-- title:
--   Corollary 21 — binary stabilizer completion: s ≤ |∪A_i| independent commuting signed Pauli strings, rank 2^{M−s}, scalar compression
-- statement:
--   Let $H'=\sum_iO_i$ be a finite sum of Hermitian operators on $M$ qubits, with $O_i$ supported within $A_i$, and let $|S_0\rangle$ be a pure stabilizer state on the same system. There are $s\le|\bigcup_iA_i|$ independent commuting signed Pauli strings $\kappa_1,\dots,\kappa_s$, each supported within some $A_i$, whose common $+1$ projector $P_*$ has rank $2^{M-s}$. Every operator supported within any $A_i$ compresses to a scalar on $\mathrm{Im}\,P_*$, and $P_*H'P_*=E_*P_*$ with $E_*\le\langle S_0|H'|S_0\rangle$.
--
--   Differences from the source:
--   - encoding: independent signed Pauli strings → no product of a nonempty subfamily equals ±I; reason: the usual meaning for commuting Hermitian Pauli strings
-- source:
--   Wei, Han, Li, Liu, NLTM Hamiltonians from gauged sheaf quantum locally testable codes, arXiv:2609.40220v1, Corollary 21, p. 33

import Mathlib
import Definitions.hex_4f.hex_67.Def_NLTMGauged_Qudit

open Matrix

namespace NLTMGauged

/-- **Corollary 21** (binary stabilizer completion, arXiv:2609.40220v1, p. 33). Let
`H' = Σ_i O_i` be a finite sum of Hermitian operators on `M` qubits with `O_i` supported within
`A_i`, and `|S_0⟩` a pure stabilizer state. There are `s ≤ |∪_i A_i|` independent commuting
signed Pauli strings `κ_1, …, κ_s`, each supported within some `A_i`, whose common `+1` projector
`P_*` has rank `2^{M−s}`; every operator supported within any `A_i` compresses to a scalar on
`Im P_*`, and `P_* H' P_* = E_* P_*` with `E_* ≤ ⟨S_0|H'|S_0⟩`. -/
theorem corollary_21 (M : ℕ) {ι : Type} [Fintype ι] (O : ι → QOp (Fin M))
    (hO : ∀ i, (O i).IsHermitian) (A : ι → Finset (Fin M))
    (hA : ∀ i, SupportedOn (d := fun _ : Fin M => 2) (O i) (A i))
    (ψ₀ : (Fin M → Fin 2) → ℂ) (hψ : IsStabilizerState (d := fun _ : Fin M => 2) ψ₀) :
    ∃ (s : ℕ) (κ : Fin s → QOp (Fin M)),
      s ≤ (Finset.univ.biUnion A).card ∧
      (∀ j, IsSignedPauliString (κ j)) ∧ PauliIndependent κ ∧
      (∀ j j', κ j * κ j' = κ j' * κ j) ∧
      (∀ j, ∃ i, SupportedOn (d := fun _ : Fin M => 2) (κ j) (A i)) ∧
      (projOnto (commonFix (Set.range κ))).rank = 2 ^ (M - s) ∧
      (∀ i, ∀ X : QOp (Fin M), SupportedOn (d := fun _ : Fin M => 2) X (A i) →
        ∃ c : ℂ, projOnto (commonFix (Set.range κ)) * X * projOnto (commonFix (Set.range κ)) =
          c • projOnto (commonFix (Set.range κ))) ∧
      ∃ E : ℝ, projOnto (commonFix (Set.range κ)) * (∑ i, O i) * projOnto (commonFix (Set.range κ)) =
          (E : ℂ) • projOnto (commonFix (Set.range κ)) ∧ E ≤ expect (∑ i, O i) ψ₀ := by sorry

end NLTMGauged
