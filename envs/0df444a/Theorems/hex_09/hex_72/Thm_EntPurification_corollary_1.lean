-- Prove2me | Theorems.hex_09.hex_72.Thm_EntPurification_corollary_1
-- name    : EntPurification.corollary_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:22:26.095547+00:00
-- url     : https://prove2.me/theorems/097289ab-68ac-585c-84a4-6f1f54d08adb
-- title:
--   Corollary 1: $E_{LOq}(\rho)\ge I_q(\rho)/2$ and $E_{LOq}(\rho)\ge I_c^\infty(\rho)$
-- statement:
--   For every bipartite density matrix $\rho$: $E_{LOq}(\rho)\ge I_q(\rho)/2$ and $E_{LOq}(\rho)\ge I_c^\infty(\rho)=\lim_nI_c(\rho^{\otimes n})/n$.
--
--   Differences from the source:
--   - encoding: I_c^∞(ρ) = lim_n Ic(ρ^{⊗n})/n → limsup_n ENNReal.ofReal (Ic(ρ^{⊗n})/n); reason: where the limit exists the limsup equals it (Ic is superadditive and bounded by 2n log d_{AB}, so it does); the limsup in ℝ≥0∞ has no junk value
--   - reading: Eq. (1): E_LOq(ρ) = lim_{ε→0} inf{m/n | ∃ L_LOq, D(L_LOq(|Ψ−⟩⟨Ψ−|^{⊗m}), ρ^{⊗n}) ≤ ε}, L_LOq using o(n) quantum communication → ELOq ρ = sup_{ε>0} R(ε), R(ε) = inf of rates R for which there are m_n, c_n ∈ ℕ with c_n/n → 0, limsup m_n/n ≤ R and, for all large n, an LOq protocol of cost ≤ c_n taking |Ψ−⟩⟨Ψ−|^{⊗m_n} (Alice holding the first qubit of each singlet) to within Bures distance ε of ρ^{⊗n}; reason: o(n) is a property of a sequence of protocols, so Eq. (1) is read as a rate over sequences; R(ε) is nonincreasing in ε, so the limit ε → 0 is the supremum over ε > 0
--   - reading: local operations (TCP maps on one party, ancillas allowed) assisted by m qubits of classical or quantum communication (pp. 1, 4, 7) → IsLOq m L: L is a finite composition of local Kraus-form channels of Alice or of Bob (any finite output) and transmissions of q-qubit registers in either direction, of total cost Σ q ≤ m; reason: the paper gives no formal protocol model; classical messages are sent as qubits ("we may as well call all communication quantum communication", p. 1); measurements with classical registers are TCP maps
--   - encoding: E_LOq(ρ) a nonnegative number → ELOq ρ : ℝ≥0∞ (⊤ if no rate is achievable); real quantities enter through ENNReal.ofReal; reason: every compared real quantity (Ep/n, Ic/n, Iq/2) is nonnegative, so ENNReal.ofReal is exact; the infimum of an empty set of rates is ⊤ rather than a junk 0
--   - encoding: max over local measurements M_A, M_B (Eq. (21)) → Ic: sSup over POVMs with finite outcome sets Fin k, Fin l; reason: the set of values is nonempty and bounded above (by Iq); max vs sup is the attainment question, not used
--   - encoding: ρ^{⊗n} on (H_A ⊗ H_B)^{⊗n}, Alice holding all A factors → tensorPow ρ n on (Fin n → A) × (Fin n → B), entries ∏ᵢ ρ_{(xᵢ,yᵢ),(x′ᵢ,y′ᵢ)}; reason: the standing grouping of Alice's copies (Eqs. (1)-(3)); a reordering of tensor factors
--   - encoding: finite-dimensional Hilbert spaces H_dA ⊗ H_dB, operators and vectors on them → finite index types A, B; operators Matrix (A × B) (A × B) ℂ (Kronecker order), vectors A × B → ℂ, density matrices WildeQIT.IsDensityOperator, channels Kraus-form WildeQIT.QChannel; reason: every finite-dimensional Hilbert space with a basis is ℂ^A; every TCP map has a Kraus form
--   - encoding: log, S, H, η (base unspecified; bits by the paper's normalization: an EPR pair has Ep = 1) → Real.logb 2, published vnEntropy and binaryEntropy in bits; reason: the paper's values (Ep = 1 on Bell states, Ic = k for k EPR pairs, C₁ = 1 − H) fix base 2
-- source:
--   arXiv:quant-ph/0202044v3, Corollary 1, p. 7

import Mathlib
import Definitions.hex_1b.hex_82.Def_EntPurification_Measures
import Definitions.hex_ef.hex_a6.Def_EntPurification_LOq

/-!
Terhal, Horodecki, Leung, DiVincenzo, *The entanglement of purification*,
arXiv:quant-ph/0202044v3, Corollary 1, p. 7.
-/

open Matrix Filter Topology
open scoped Kronecker ComplexOrder ENNReal

namespace EntPurification

open WildeQIT

/-- **Corollary 1** (p. 7). `E_LOq(ρ) ≥ Iq(ρ)/2` and `E_LOq(ρ) ≥ I_c^∞(ρ)`, where
`I_c^∞(ρ) = lim_n Ic(ρ^{⊗n})/n` (here its `limsup`). -/
theorem corollary_1 {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (ρ : Matrix (A × B) (A × B) ℂ) (hρ : IsDensityOperator ρ) :
    ENNReal.ofReal (Iq ρ / 2) ≤ ELOq ρ ∧
    limsup (fun n : ℕ => ENNReal.ofReal (Ic (tensorPow ρ n) / n)) atTop ≤ ELOq ρ := by sorry

end EntPurification
