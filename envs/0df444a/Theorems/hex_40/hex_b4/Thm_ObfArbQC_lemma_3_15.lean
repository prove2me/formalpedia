-- Prove2me | Theorems.hex_40.hex_b4.Thm_ObfArbQC_lemma_3_15
-- name    : ObfArbQC.lemma_3_15
-- status  : Disproved
-- author  : @Iris Ye
-- created : 2026-12-07T09:28:24.533773+00:00
-- url     : https://prove2.me/theorems/40b413bf-2b23-594e-8acf-d68c61a9f444
-- title:
--   Lemma 3.15: $\mathfrak D_{\mathsf{3fold}}$ is an S-preserving $\frac{1}{d(d+1)}$-approximate $\Pi^{\mathsf{eq}}$-restricted 2-design
-- statement:
--   Let $1\le d\le 2^n$ and $S=\mathrm{span}\{|x\rangle:x\in\{0,1\}^n\setminus[d]\}$. The ensemble $\mathfrak D_{\mathsf{3fold}}=\{Z_{f_3}H_dZ_{f_2}H_dZ_{f_1}\}$ (Definition 3.14, $f_1,f_2,f_3:[d]\to[d]$ independent and uniform) is an $S$-preserving $\frac{1}{d(d+1)}$-approximate $\Pi^{\mathsf{eq}}$-restricted 2-design on $n$ qubits (Definition 3.13): every unitary in it fixes $S$ pointwise, and its restriction $U_{S^\perp}$ to $S^\perp=\mathrm{span}\{|x\rangle:x\in[d]\}$ satisfies
--   $$\big\|\mathbb E\,[U_{S^\perp}^{\otimes2}\Pi^{\mathsf{eq}}U_{S^\perp}^{\dagger,\otimes2}]-\mathbb E_{C\sim\mu^{\mathsf{Haar}}_d}[C^{\otimes2}\Pi^{\mathsf{eq}}C^{\dagger,\otimes2}]\big\|_{\mathsf{op}}\le\frac{1}{d(d+1)}$$
--   and the same bound for the inverse twirl $\mathbb E\,[U_{S^\perp}^{\dagger,\otimes2}\Pi^{\mathsf{eq}}U_{S^\perp}^{\otimes2}]$.
--
--   Together with Theorem 3.7 this shows that $\mathsf{sPRU}(\mathfrak D_{\mathsf{3fold}}|_{S^\perp})$ is a statistical strong PRU on $S^\perp$ whose unitaries are efficiently implementable and fix $S$.
--
--   Differences from the source:
--   - encoding: d ≤ 2^n (standing assumption of Section 3.3.2) with ω_d = e^{2πi/d} → hypotheses 1 ≤ d and d ≤ 2^n; reason: d = 0 makes ω_d undefined; the hypothesis only excludes that undefined case
--   - reading: every U ∈ Supp(D) decomposes as 1_S ⊕ U_{S⊥} → almost every U under the distribution; reason: D_3fold is a finite uniform ensemble, so almost every and every element of the support agree
-- source:
--   Huang, Tang, Obfuscation of Arbitrary Quantum Circuits (via Subspace-Preserving Pseudorandom Unitary), arXiv:2601.08969v2, Lemma 3.15 and Definitions 3.13, 3.14, pp. 19-20 (PDF 19-20)

import Mathlib
import Definitions.hex_f3.hex_c3.Def_ObfArbQC_SPRU_Defs

set_option autoImplicit false

open scoped Matrix ComplexOrder

noncomputable section

namespace ObfArbQC

open QAlgorithms.Complexity QAdvFew.PoQOracle.Supplement MeasureTheory

/-- **Lemma 3.15** (arXiv:2601.08969v2, p. 20): for `1 ≤ d ≤ 2^n`, `𝔇_3fold` is an `S`-preserving
`1/(d(d+1))`-approximate `Π^eq`-restricted 2-design on `n` qubits, `S = span{|x⟩}_{x ∈ {0,1}^n ∖ [d]}`. -/
theorem lemma_3_15 (n d : ℕ) (hd : 1 ≤ d) (hdn : d ≤ 2 ^ n) :
    IsSPresApproxRestricted2Design n d (D3fold n d) (piEq d) (1 / ((d : ℝ) * ((d : ℝ) + 1))) := by sorry

end ObfArbQC
