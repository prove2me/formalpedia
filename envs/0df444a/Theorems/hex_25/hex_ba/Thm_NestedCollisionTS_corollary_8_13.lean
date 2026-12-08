-- Prove2me | Theorems.hex_25.hex_ba.Thm_NestedCollisionTS_corollary_8_13
-- name    : NestedCollisionTS.corollary_8_13
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:15:45.145561+00:00
-- url     : https://prove2.me/theorems/25ba91a8-f18f-5a55-9331-38ad206213bc
-- title:
--   Corollary 8.13 — the same bound O(S^{2ℓ}/M^ℓ) + O((ST)^{ℓ+1}/N)^S with mixed S-qubit advice
-- statement:
--   **Corollary 8.13** (arXiv:2602.23763v3, p. 51). Take any $\{y_H\}$, any algorithm $\mathcal A'$ with $T$ queries and $T$ `Output` operations where $T=\Omega(S^{2\ell})$, and any $S$-qubit mixed advice $\rho_{st}=(N^M2^{M^\ell})^{-1}\sum_{H,\hat r}(\rho_{H,\hat r})_{XUW}\otimes|\hat r\rangle\langle\hat r|_R\otimes|H\rangle\langle H|_D$. Then the probability that $\mathcal A'$ recognizes a random $\ell$-tuple of sum $y_H$, namely $\mathrm{Tr}(\Pi_{\mathsf{FlipTest}}\,\rho\,\Pi_{\mathsf{FlipTest}})$ with $\rho=\rho_{st}\otimes|0\rangle\langle0|_{ASB}$, is at most $O(S^{2\ell}/M^\ell)+O((ST)^{\ell+1}/N)^S$.
--
--   The constants are read as in Theorem 8.11.
--
--   Differences from the source:
--   - encoding: "T = Ω(S^{2ℓ})" and the two O's → ∀ c_T, ∃ C N_*: T ≥ c_T S^{2ℓ}; bound C S^{2ℓ}/M^ℓ + (C (ST)^{ℓ+1}/N)^S; reason: standing asymptotic convention of the plan (BRIEF standing assumption 1)
--   - encoding: 𝒜' a unitary on XUWARD with PhO queries and Output operations (p. 38) → a list of unitaries on Q × A, PhO queries and Output operations, each reading x, u through a port into Q × A; Gen the Householder reflection mapping |0⟩ to the uniform superposition; reason: format of the registers; every quantity uses Gen only on |0⟩_S and through Gen† followed by Π_reset or a norm
--   - encoding: S-qubit mixed advice → Q with Fintype.card Q = 2^S, S ≥ 1, and a density matrix ρ_{H,r̂} on Q for every H, r̂; reason: p. 51
-- source:
--   Hao, Huang, Liu, On the Need for (Quantum) Memory with Short Outputs, arXiv:2602.23763v3, Corollary 8.13, p. 51

import Mathlib
import Definitions.hex_72.hex_d2.Def_NestedCollisionTS_Basic
import Definitions.hex_70.hex_c3.Def_NestedCollisionTS_Models
import Definitions.hex_cf.hex_84.Def_NestedCollisionTS_Compressed
import Definitions.hex_a9.hex_9a.Def_NestedCollisionTS_Advice

set_option autoImplicit false

open NestedCollisionTS

namespace NestedCollisionTS

/-- **Corollary 8.13** (arXiv:2602.23763v3, p. 51; success probability in finding a random
`ℓ`-tuple with mixed advice). For all `{y_H}` and all algorithms `𝒜'` with `T` oracle queries and
`T` `Output` operations where `T = Ω(S^{2ℓ})`, and any `S`-qubit mixed advice
`ρ_st = (N^M 2^{M^ℓ})^{-1} ∑_{H, r̂} (ρ_{H,r̂})_{XUW} ⊗ |r̂⟩⟨r̂|_R ⊗ |H⟩⟨H|_D`, the probability that
`𝒜'` succeeds in finding a randomly generated `ℓ`-tuple of sum `y_H` (`Tr(Π_FlipTest ρ Π_FlipTest)`
with `ρ = ρ_st ⊗ |0⟩⟨0|_{ASB}`) is at most `O(S^{2ℓ}/M^ℓ) + O((ST)^{ℓ+1}/N)^S`.

Reading as in Theorem 8.11; each `ρ_{H,r̂}` is a density matrix on the `S`-qubit register. -/
theorem corollary_8_13 (l : ℕ) (hl : 1 ≤ l) (cT : ℝ) (hcT : 0 < cT) :
    ∃ C : ℝ, 0 < C ∧ ∃ Nstar : ℕ, ∀ {Q : Type} [Fintype Q] [DecidableEq Q] (n M S T : ℕ)
      [NeZero M], Nstar ≤ 2 ^ n → 1 ≤ S → Fintype.card Q = 2 ^ S → cT * (S : ℝ) ^ (2 * l) ≤ T →
      ∀ (A' : AdvAlg Q M l n) (yH : DStd M n → Fin (2 ^ n))
        (adv : DStd M n → OutReg M l 1 → Matrix Q Q ℂ), A'.Bounded T →
        (∀ H r, IsDensity (adv H r)) →
        pFlipMixed A' yH (mixedAdvice A' adv) ≤
          C * (S : ℝ) ^ (2 * l) / (M : ℝ) ^ l +
            (C * ((S : ℝ) * T) ^ (l + 1) / 2 ^ n) ^ S := by sorry

end NestedCollisionTS
