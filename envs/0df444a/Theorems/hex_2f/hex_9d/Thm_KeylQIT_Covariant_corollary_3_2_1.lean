-- Prove2me | Theorems.hex_2f.hex_9d.Thm_KeylQIT_Covariant_corollary_3_2_1
-- name    : KeylQIT.Covariant.corollary_3_2_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T14:31:45.262607+00:00
-- url     : https://prove2.me/theorems/2f9d2ef3-2d16-54bc-b0a8-35aa0f6bf4ab
-- title:
--   Corollary 3.2.1 (Ancilla form; corrected: dim K = dim(H)³ for H ≠ 0) — every channel is $T^*(\rho)=\operatorname{tr}_K(U(\rho\otimes\rho_0)U^*)$
-- statement:
--   Let $H$ be a finite-dimensional Hilbert space and $T:B(H)\to B(H)$ a channel (completely positive and unital, Heisenberg picture), with Schrödinger dual $T^*$.
--
--   1. There are a finite-dimensional Hilbert space $K$, a pure state $\rho_0=|\psi\rangle\langle\psi|$ of $K$ ($\psi$ a unit vector) and a unitary $U:H\otimes K\to H\otimes K$ such that $T^*(\rho)=\operatorname{tr}_K\big(U(\rho\otimes\rho_0)U^*\big)$ for every $\rho$ (Equation (3.33)).
--   2. If $H\neq0$, $K$, $\rho_0$ and $U$ can moreover be chosen with $\dim K=(\dim H)^3$.
--
--   Differences from the source:
--   - correction: 'It is allways possible, to choose K such that dim(K) = dim(H)³ holds' (for every H) → the dimension clause is stated for H ≠ 0 (Nonempty n →); the existence clause (3.33) is kept for every H, including H = 0; reason: false as printed at H = 0: then dim K = 0³ = 0, K = 0 carries no unit vector and hence no pure state ρ0, while T = 0 is a channel on B(0) = 0 (T(1) = 1 since 1 = 0); for H ≠ 0 the proof (p. 31) works: a minimal Stinespring space has dim ≤ d²·d = d³ (Theorem 2.3.2) and can be padded to dimension d³
--   - encoding: T*(ρ) = tr_K(U(ρ ⊗ ρ0)U*) (3.33) for states ρ, with T* the dual map T*ρ(A) = ρ(TA) → QCMILowerBound.hsDual T ρ = partialTrace (U * (ρ ⊗ₖ ketbra ψ) * Uᴴ) for every matrix ρ, where tr(hsDual T ρ · A) = tr(ρ T(A)); reason: states are density matrices (p. 13); both sides are linear in ρ and density operators span B(H), so the identity on states and on all ρ are equivalent
--   - encoding: a pure state ρ0 of K → ρ0 = |ψ⟩⟨ψ| for a unit vector ψ ∈ ℂ^k (star ψ ⬝ᵥ ψ = 1); reason: pure states of B(K) are exactly the one-dimensional projections |ψ⟩⟨ψ| of unit vectors; same instances
--   - encoding: channel T (unital completely positive map in the Heisenberg picture, p. 20) → IsChannel T: T ⊗ Id_r positive on B(H1 ⊗ ℂ^r) for every r ∈ ℕ, and T(1) = 1; reason: Definition 2.3.1 and the standing convention 'channels are unital' (p. 20); same instances
--   - encoding: finite-dimensional Hilbert spaces H, H1, H2, K (p. 12: "we can choose H = C^d") → ℂ^n for a finite index type n (Fintype n); H ⊗ K = ℂ^(n × k); operators are matrices, A ⊗ B the Kronecker product, V* the conjugate transpose; the space K the theorem produces is an existential finite type; reason: every finite-dimensional Hilbert space is unitarily isomorphic to some ℂ^n; same instances
-- source:
--   Keyl, Fundamentals of Quantum Information Theory, arXiv:quant-ph/0202122v1, Corollary 3.2.1, p. 31

import Mathlib
import Definitions.hex_88.hex_53.Def_KeylQIT_Channels_IsCompletelyPositive
import Definitions.hex_6c.hex_4a.Def_KeylQIT_Covariant_IsAncillaForm

open scoped Matrix Kronecker

namespace KeylQIT.Covariant

/-- **Corollary 3.2.1 (ancilla form)**, Keyl, *Fundamentals of Quantum Information Theory*,
arXiv:quant-ph/0202122v1, p. 31 (dimension clause for `H ≠ 0`). Let `T : B(H) → B(H)` be a channel
(completely positive and unital, Heisenberg picture), `H = ℂ^n`.

1. There are a finite-dimensional Hilbert space `K = ℂ^k`, a pure state `ρ₀ = |ψ⟩⟨ψ|` of `K` and a
   unitary `U` on `H ⊗ K` with `T*(ρ) = tr_K(U (ρ ⊗ ρ₀) U*)` (3.33).
2. If `H ≠ 0`, `K` can moreover be chosen with `dim K = (dim H)³`. -/
theorem corollary_3_2_1 {n : Type} [Fintype n] [DecidableEq n]
    (T : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) (hT : KeylQIT.Channels.IsChannel T) :
    (∃ (k : Type) (_ : Fintype k) (_ : DecidableEq k) (U : Matrix (n × k) (n × k) ℂ) (ψ : k → ℂ),
      IsAncillaForm T U ψ) ∧
    (Nonempty n → ∃ (k : Type) (_ : Fintype k) (_ : DecidableEq k)
      (U : Matrix (n × k) (n × k) ℂ) (ψ : k → ℂ),
      Fintype.card k = Fintype.card n ^ 3 ∧ IsAncillaForm T U ψ) := by sorry

end KeylQIT.Covariant
