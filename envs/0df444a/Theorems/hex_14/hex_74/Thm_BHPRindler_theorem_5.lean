-- Prove2me | Theorems.hex_14.hex_74.Thm_BHPRindler_theorem_5
-- name    : BHPRindler.theorem_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:49:40.027101+00:00
-- url     : https://prove2.me/theorems/1474b448-a6cb-5b87-9494-390afde84165
-- title:
--   Theorem 5 (private quantum capacity) — $Q_p(\mathrm{id},E)=\max_\psi\frac12I(A';E_c)_\rho$
-- statement:
--   Let $E:A\to E$ be a quantum channel (finite dimensions, $A\neq0$) with an isometric extension $V:A\to E\otimes E_c$ and complementary channel $E_c(\cdot)=\operatorname{Tr}_EV\cdot V^\dagger$. The private quantum capacity of the wiretap channel $(\mathrm{id}_A,E)$, whose channel from Alice to Bob is noiseless, is
--   $$Q_p(\mathrm{id},E)=\max_{\psi}\tfrac12I(A';E_c)_\rho,\qquad\rho=(\mathrm{id}\otimes E_c)(\psi),$$
--   the maximum over pure states $|\psi\rangle_{A'A}$ with $A'$ of any finite dimension. The maximum is attained, already with $A'\cong A$; every rate below it is achievable and no rate above it is.
--
--   Differences from the source:
--   - reading: Hilbert spaces of Section 2 (dimension unstated) → finite index types (finite-dimensional systems); reason: Section 2 is read for finite dimensions: the converse uses Lemma 9 (Alicki–Fannes), stated for finite-dimensional systems, and the max of Theorem 5 is attained; declared in the plan
--   - encoding: max over pure states ψ_{A′A} → a maximizer ψ₀ on A′ = A whose value dominates the value of every unit vector on every finite A′, and Q_p equals this value; reason: max = supremum plus attainment; any pure ψ_{A′A} has the same ½ I(A′;E_c) as a purification on A′ ≅ A
--   - encoding: channel from Alice to Eve with isometric extension U_E → WildeQIT.QChannel E and any isometry V with V†V = I and E(X) = Tr_{E_c}(VXV†); reason: every finite-dimensional channel has one; the statement holds for every extension
--   - encoding: Hilbert space A → nonempty finite index type a; reason: dim A ≥ 1
--   - encoding: capacity = supremum of achievable rates, codes with ⌊nQ⌋ qubits → sSup in EReal of the real achievable rates, ⌊nQ⌋ as Nat.floor (every rate ≤ 0 is achieved by the trivial 0-qubit code); reason: Lean convention; the set is nonempty and the value is the same; EReal avoids the junk value of a real sSup
--   - encoding: quantum channels (completely positive trace-preserving maps) → Kraus families: WildeQIT.QChannel for the given finite-dimensional channels, the countable KrausChannel for encoders and decoders; reason: Choi–Kraus theorem: the same channels
-- source:
--   Brádler, Hayden, Panangaden, Quantum Communication in Rindler Spacetime, arXiv:1007.0997v3, Theorem 5, p. 8

import Mathlib
import Definitions.hex_59.hex_a2.Def_BHPRindler_Capacities

open Matrix
open scoped Kronecker ComplexOrder ComplexConjugate

namespace BHPRindler

/-- **Theorem 5** (private quantum capacity; arXiv:1007.0997v3, p. 8). Let `E : A → E` be a
quantum channel (finite dimensions) with isometric extension `V : A → E ⊗ E_c` and complementary
channel `E_c(·) = Tr_E V · V†`. The private quantum capacity `Q_p(id, E)` of the wiretap channel
whose Alice–Bob channel is noiseless is `max ½ I(A'; E_c)_ρ`, the maximum over all pure states
`|ψ⟩_{A'A}` (any finite-dimensional `A'`) of `½ I(A'; E_c)` at `ρ = (id ⊗ E_c)(ψ)`; the maximum
is attained with `A' ≅ A`, every rate below it is achievable and no rate above it is. -/
theorem theorem_5 {a e f : Type} [Fintype a] [DecidableEq a] [Nonempty a]
    [Fintype e] [DecidableEq e] [Fintype f] [DecidableEq f]
    (E : WildeQIT.QChannel a e) (V : Matrix (e × f) a ℂ) (hV : IsIsoExt V E) :
    ∃ ψ₀ : a × a → ℂ, DepolGaussian.IsUnitVec ψ₀ ∧
      let M : ℝ := ZeroCapacityChannels.qMutualInfo
        (idTensor (complementOf V) (DepolGaussian.pureState ψ₀)) / 2
      (∀ (r : Type) [Fintype r] [DecidableEq r] (ψ : r × a → ℂ), DepolGaussian.IsUnitVec ψ →
        ZeroCapacityChannels.qMutualInfo
          (idTensor (complementOf V) (DepolGaussian.pureState ψ)) / 2 ≤ M) ∧
      privateQuantumCapacity (idFam a) (qfam E) = (M : EReal) ∧
      (∀ R : ℝ, R < M → IsAchievablePrivateRate (idFam a) (qfam E) R) ∧
      (∀ R : ℝ, M < R → ¬ IsAchievablePrivateRate (idFam a) (qfam E) R) := by sorry

end BHPRindler
