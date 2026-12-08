-- Prove2me | Theorems.hex_03.hex_78.Thm_EntPurification_example_1
-- name    : EntPurification.example_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:22:53.504477+00:00
-- url     : https://prove2.me/theorems/03787ca0-37fc-53b5-8db8-0c4d55283df6
-- title:
--   Example 1 (All correlation is classical correlation)
-- statement:
--   Let $p$ be a probability vector on a finite set, $\{a_i\}$ and $\{b_i\}$ orthonormal families in $H_A$ and $H_B$, and $\rho=\sum_ip_i|a_i\rangle\langle a_i|\otimes|b_i\rangle\langle b_i|$. Then
--   (i) $I_q(\rho)/2=H(p)/2$;
--   (ii) $E_p(\rho^{\otimes n})\ge nH(p)$ for every $n$;
--   (iii) $E_{LOq}(\rho)=E_p^\infty(\rho)=\lim_nE_p(\rho^{\otimes n})/n$, and $E_{LOq}(\rho)>I_q(\rho)/2$ when $H(p)>0$;
--   (iv) the classical mutual information lower bound is achieved: $\lim_nI_c(\rho^{\otimes n})/n=E_{LOq}(\rho)$.
--
--   Differences from the source:
--   - generalization: p. 7: "We present a simple example for which E_LOq(ρ) = E_p^∞(ρ) > Iq(ρ)/2" (an existence claim, witnessed by Example 1) → the strict inequality ENNReal.ofReal (Iq ρ / 2) < ELOq ρ for every member of Example 1's family with 0 < H(p), and E_LOq = E_p^∞ for every p; reason: the sentence asserts that the example exhibits the strict inequality; the Lean asserts it for every correlated member of the family (H(p) > 0, e.g. p uniform on two outcomes), which implies the existence claim; for H(p) = 0 the state is the product state |a₁b₁⟩, both sides are 0 and the paper makes no claim about it
--   - reading: E_p^∞(ρ) = lim_n Ep(ρ^{⊗n})/n; "we do achieve the classical mutual information lower bound" → Tendsto of ENNReal.ofReal (Ep(ρ^{⊗n})/n) and of ENNReal.ofReal (Ic(ρ^{⊗n})/n) to ELOq ρ; reason: the limit statements assert existence of the limits and their value; the lower bound referred to is I_c^∞ ≤ E_LOq of Corollary 1
--   - reading: Eq. (1): E_LOq(ρ) = lim_{ε→0} inf{m/n | ∃ L_LOq, D(L_LOq(|Ψ−⟩⟨Ψ−|^{⊗m}), ρ^{⊗n}) ≤ ε}, L_LOq using o(n) quantum communication → ELOq ρ = sup_{ε>0} R(ε), R(ε) = inf of rates R for which there are m_n, c_n ∈ ℕ with c_n/n → 0, limsup m_n/n ≤ R and, for all large n, an LOq protocol of cost ≤ c_n taking |Ψ−⟩⟨Ψ−|^{⊗m_n} (Alice holding the first qubit of each singlet) to within Bures distance ε of ρ^{⊗n}; reason: o(n) is a property of a sequence of protocols, so Eq. (1) is read as a rate over sequences; R(ε) is nonincreasing in ε, so the limit ε → 0 is the supremum over ε > 0
--   - reading: local operations (TCP maps on one party, ancillas allowed) assisted by m qubits of classical or quantum communication (pp. 1, 4, 7) → IsLOq m L: L is a finite composition of local Kraus-form channels of Alice or of Bob (any finite output) and transmissions of q-qubit registers in either direction, of total cost Σ q ≤ m; reason: the paper gives no formal protocol model; classical messages are sent as qubits ("we may as well call all communication quantum communication", p. 1); measurements with classical registers are TCP maps
--   - encoding: E_LOq(ρ) a nonnegative number → ELOq ρ : ℝ≥0∞ (⊤ if no rate is achievable); real quantities enter through ENNReal.ofReal; reason: every compared real quantity (Ep/n, Ic/n, Iq/2) is nonnegative, so ENNReal.ofReal is exact; the infimum of an empty set of rates is ⊤ rather than a junk 0
--   - encoding: ρ^{⊗n} on (H_A ⊗ H_B)^{⊗n}, Alice holding all A factors → tensorPow ρ n on (Fin n → A) × (Fin n → B), entries ∏ᵢ ρ_{(xᵢ,yᵢ),(x′ᵢ,y′ᵢ)}; reason: the standing grouping of Alice's copies (Eqs. (1)-(3)); a reordering of tensor factors
--   - encoding: Ep(ρ) = min over purifications ψ ∈ H_{AA′} ⊗ H_{BB′} of E(ψ) (Eq. (4)) → Ep ρ = sInf over all a, b : ℕ and unit vectors ψ on (A × Fin a) × (B × Fin b) with Tr_{A′B′}|ψ⟩⟨ψ| = ρ of S(Tr_{AA′}|ψ⟩⟨ψ|); reason: every finite purifying system is Fin a up to relabelling, which does not change the entropy; attainment of the minimum is the separate Lemma 1; the set is nonempty for a density matrix and bounded below by 0
--   - encoding: max over local measurements M_A, M_B (Eq. (21)) → Ic: sSup over POVMs with finite outcome sets Fin k, Fin l; reason: the set of values is nonempty and bounded above (by Iq); max vs sup is the attainment question, not used
--   - encoding: log, S, H, η (base unspecified; bits by the paper's normalization: an EPR pair has Ep = 1) → Real.logb 2, published vnEntropy and binaryEntropy in bits; reason: the paper's values (Ep = 1 on Bell states, Ic = k for k EPR pairs, C₁ = 1 − H) fix base 2
-- source:
--   arXiv:quant-ph/0202044v3, Example 1, p. 8

import Mathlib
import Definitions.hex_1b.hex_82.Def_EntPurification_Measures
import Definitions.hex_ef.hex_a6.Def_EntPurification_LOq

/-!
Terhal, Horodecki, Leung, DiVincenzo, *The entanglement of purification*,
arXiv:quant-ph/0202044v3, Example 1, p. 8 (and the sentence before it, p. 7).
-/

open Matrix Filter Topology
open scoped Kronecker ComplexOrder ENNReal

namespace EntPurification

open WildeQIT

/-- **Example 1 (All correlation is classical correlation)** (p. 8). Let
`ρ = ∑ᵢ pᵢ |aᵢ⟩⟨aᵢ| ⊗ |bᵢ⟩⟨bᵢ|` with `{aᵢ}`, `{bᵢ}` orthonormal and `p` a probability vector. Then
(i) `Iq(ρ)/2 = H(p)/2`; (ii) `Ep(ρ^{⊗n}) ≥ n H(p)` for every `n`; (iii) `E_LOq(ρ) = E_p^∞(ρ)`
(the limit of `Ep(ρ^{⊗n})/n`), and `E_LOq(ρ) > Iq(ρ)/2` when `H(p) > 0` (p. 7); (iv) the
classical mutual information lower bound is achieved: `lim_n Ic(ρ^{⊗n})/n = E_LOq(ρ)`. -/
theorem example_1 {ι A B : Type} [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] (p : ι → ℝ) (hp : IsProbVec p) (a : ι → A → ℂ) (b : ι → B → ℂ)
    (ha : ∀ i j, ∑ x, star (a i x) * a j x = if i = j then 1 else 0)
    (hb : ∀ i j, ∑ y, star (b i y) * b j y = if i = j then 1 else 0) :
    let ρ : Matrix (A × B) (A × B) ℂ := ∑ i, ((p i : ℝ) : ℂ) • (proj (a i) ⊗ₖ proj (b i))
    Iq ρ / 2 = shannon p / 2 ∧
    (∀ n : ℕ, n * shannon p ≤ Ep (tensorPow ρ n)) ∧
    Tendsto (fun n : ℕ => ENNReal.ofReal (Ep (tensorPow ρ n) / n)) atTop (𝓝 (ELOq ρ)) ∧
    (0 < shannon p → ENNReal.ofReal (Iq ρ / 2) < ELOq ρ) ∧
    Tendsto (fun n : ℕ => ENNReal.ofReal (Ic (tensorPow ρ n) / n)) atTop (𝓝 (ELOq ρ)) := by sorry

end EntPurification
