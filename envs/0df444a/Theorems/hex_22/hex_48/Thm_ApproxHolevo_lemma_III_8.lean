-- Prove2me | Theorems.hex_22.hex_48.Thm_ApproxHolevo_lemma_III_8
-- name    : ApproxHolevo.lemma_III_8
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:14:35.424482+00:00
-- url     : https://prove2.me/theorems/2248ee32-4b48-5722-b341-f65f7cf35891
-- title:
--   Lemma III.8: for $|A||B|\le6$, $\mathrm{EB}(\mathcal N)$ is the optimal value of the PPT-constrained SDP (10)
-- statement:
--   Let $\mathcal N:A\to B$ be a quantum channel with $|A||B|\le6$. Then $\mathrm{EB}(\mathcal N)$ is the solution of the SDP (10):
--   minimize $\mu$ subject to $\operatorname{Tr}_BZ_{AB}\le\mu1_A$, $Z_{AB}\ge\mathcal N_{AB}-M_{AB}$, $Z_{AB}\ge0$, $M_{AB}\ge0$, $\operatorname{Tr}_BM_{AB}=1_A$, $M_{AB}^{T_B}\ge0$, with $\mathcal N_{AB}$ the Choi operator (1). That is, $\mathrm{EB}(\mathcal N)$ is a feasible value and every feasible $\mu$ is at least $\mathrm{EB}(\mathcal N)$.
--
--   Differences from the source:
--   - reading: EB(N) "is the solution to the SDP" → IsLeast: EB(N) is feasible and a lower bound of the feasible μ; reason: the solution of a minimization is its attained optimal value
--   - encoding: Loewner inequalities X ≤ Y → Y − X positive semidefinite; reason: definition of the Loewner order
--   - encoding: finite-dimensional systems and quantum channels (linear CPTP maps) → matrices indexed by finite types; channels as maps on matrices with a Kraus form; reason: same objects up to a choice of basis; a Kraus form is equivalent to linear CPTP (Choi)
--   - encoding: ‖Φ‖⋄ = max over X_{A′A} of ‖(id ⊗ Φ)X‖₁/‖X‖₁ → real sSup of the ratios over nonzero X with reference A′ = A, unhalved; reason: for a linear map the ratios are bounded and the maximum is attained
--   - encoding: EB(N), the smallest ε ∈ [0,1] with min_{M ∈ E} ½‖N − M‖⋄ ≤ ε → sInf {ε ∈ [0,1] | ∃ M entanglement-breaking channel, ½‖N − M‖⋄ ≤ ε}, EB as separable Choi operator; reason: the set contains 1 for a channel, so the infimum is the smallest such ε (the minimum over E is attained)
--   - reading: quantum systems A (finite-dimensional Hilbert spaces carrying states) → A nonempty ([Nonempty A]); reason: states exist only for dim H_A ≥ 1; for a 0-dimensional A the statement degenerates (the SDP feasible set is all of ℝ, resp. the channel divergence and χ over an empty set of states are −∞ / 0) and is not the paper's claim
-- source:
--   F. Leditzky, E. Kaur, N. Datta, M. M. Wilde, arXiv:1709.01111v3, Lemma III.8, p. 8

import Definitions.hex_3c.hex_ca.Def_ApproxHolevo_Channels
import Definitions.hex_5a.hex_c8.Def_ApproxHolevo_EBHadamard

set_option autoImplicit false

namespace ApproxHolevo

open Matrix MeasureTheory
open scoped ComplexOrder

/-- **Lemma III.8**, arXiv:1709.01111v3, p. 8. Let `N : A → B` be a channel with `|A||B| ≤ 6`.
Then `EB(N)` is the solution (the attained minimum) of the SDP (10):
minimize `μ` subject to `Tr_B Z_{AB} ≤ μ 1_A`, `Z_{AB} ≥ N_{AB} − M_{AB}`, `Z_{AB} ≥ 0`,
`M_{AB} ≥ 0`, `Tr_B M_{AB} = 1_A`, `M_{AB}^{T_B} ≥ 0` (`N_{AB}` the Choi operator of (1)). -/
theorem lemma_III_8 {A B : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype B] [DecidableEq B]
    (N : Matrix A A ℂ → Matrix B B ℂ) (hN : IsChannel N)
    (hdim : Fintype.card A * Fintype.card B ≤ 6) :
    IsLeast {μ : ℝ | ∃ Z Mc : Matrix (A × B) (A × B) ℂ,
        ((μ : ℂ) • (1 : Matrix A A ℂ) - ptraceR Z).PosSemidef ∧
        (Z - (choi N - Mc)).PosSemidef ∧ Z.PosSemidef ∧ Mc.PosSemidef ∧
        ptraceR Mc = 1 ∧ (ptransR Mc).PosSemidef}
      (ebParam N) := by sorry

end ApproxHolevo
