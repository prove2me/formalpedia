-- Prove2me | Theorems.hex_10.hex_d0.Thm_StabExtentRank_lemma_2_4
-- name    : StabExtentRank.lemma_2_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:42:50.949811+00:00
-- url     : https://prove2.me/theorems/10d073a7-6fb1-547a-9882-6d08cef45954
-- title:
--   Lemma 2.4 — Clifford conjugation
-- statement:
--   Let $\bar{\mathcal P}_n$ be the phase-free Pauli group. Clifford conjugation has the following three properties.
--
--   1. It acts transitively on the nonidentity classes: for $p,q\ne e$ there is a Clifford $U$ with $UW_pU^\dagger\propto W_q$.
--   2. It sends any independent commuting collection $p_1,\dots,p_k$ (linearly independent over $\mathbb F_2$, with commuting representatives) to distinct single-qubit $Z$ operators: some Clifford $U$ and some injective $\sigma$ give $UW_{p_i}U^\dagger\propto Z_{\sigma(i)}$.
--   3. For a compatible signed stabilizer group $H$ (an abelian group of signed Hermitian Paulis not containing $-I$) and elements $g_1,\dots,g_k\in H$ with independent classes, the signs can also be made positive: $Ug_iU^\dagger=+Z_{\sigma(i)}$.
--
--   These standard facts of the stabilizer formalism are used to build orthonormal stabilizer bases of codes with prescribed entanglement.
--
--   Differences from the source:
--   - reading: an independent commuting collection is sent to distinct single-qubit Z operators → a family p_1..p_k, linearly independent over 𝔽₂ with commuting representatives, and a Clifford U with U W_{p_i} U† ∝ Z_{σ(i)} for an injective σ; reason: the paper works with phase-free classes, so the image is a class; distinctness is injectivity of σ
--   - reading: for a compatible signed stabilizer group the signs can also be made positive → for every abelian group H of signed Hermitian Paulis without −I and every g_1..g_k ∈ H with independent classes, U g_i U† = +Z_{σ(i)}; reason: compatible = abelian and −I ∉ H (Definition 2.5); positivity is equality with +Z_{σ(i)}
-- source:
--   Sinha and Lovitz, Improved bounds on stabilizer extent and Clifford rank, arXiv:2610.06819v1, Lemma 2.4, p. 8

import Mathlib
import Definitions.hex_93.hex_34.Def_StabilizerRank
import Definitions.hex_28.hex_73.Def_StabExtentRank_Basic

open Matrix StabilizerRank
open scoped ComplexConjugate

namespace StabExtentRank

/-- Lemma 2.4 (Clifford conjugation; arXiv:2610.06819v1, p. 8).
(1) Clifford conjugation acts transitively on the nonidentity classes of `P̄_n`;
(2) it sends any independent commuting collection `p_1, …, p_k` to distinct single-qubit `Z`
operators (up to phase);
(3) for a compatible signed stabilizer group (abelian, signed Hermitian Paulis, `-I ∉ H`) with
independent elements `g_1, …, g_k`, the signs can also be made positive: `U g_i U† = Z_{σ(i)}`. -/
theorem lemma_2_4 (n : ℕ) :
    (∀ p q : PBar n, p ≠ 0 → q ≠ 0 → ∃ U : Op n, IsCliffordUnitary U ∧ ConjClass U p q) ∧
    (∀ (k : ℕ) (p : Fin k → PBar n), LinearIndependent (ZMod 2) p →
      (∀ i j, PauliCommute (p i) (p j)) →
      ∃ U : Op n, IsCliffordUnitary U ∧ ∃ σ : Fin k → Fin n, Function.Injective σ ∧
        ∀ i, ConjClass U (p i) (zSingle (σ i))) ∧
    (∀ H : Set (Op n), IsSignedPauliGroup H →
      ∀ (k : ℕ) (g : Fin k → Op n) (p : Fin k → PBar n), (∀ i, g i ∈ H) →
      (∀ i, g i = pauliW (p i) ∨ g i = -pauliW (p i)) → LinearIndependent (ZMod 2) p →
      ∃ U : Op n, IsCliffordUnitary U ∧ ∃ σ : Fin k → Fin n, Function.Injective σ ∧
        ∀ i, U * g i * Uᴴ = pauliW (zSingle (σ i))) := by sorry

end StabExtentRank
