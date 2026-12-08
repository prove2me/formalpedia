-- Prove2me | Theorems.hex_40.hex_bb.Thm_SutterCapApprox_lemma_2_2
-- name    : SutterCapApprox.lemma_2_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:36:44.183537+00:00
-- url     : https://prove2.me/theorems/40bb54d2-df0e-57c1-888d-9171d7f334dc
-- title:
--   Lemma 2.2: the budget constraint is inactive for $S\ge S_{\max}$ and binding for $S<S_{\max}$
-- statement:
--   Let $\rho_1,\dots,\rho_N$ be density matrices on $\mathbb C^M$, $s\in\mathbb R^N_{\ge0}$ and $S\ge0$. Let $\mathcal F:=\arg\max_{p\in\Delta_N}I(p,\rho)$ and $S_{\max}:=\min_{p\in\mathcal F}\langle p,s\rangle$. If $S\ge S_{\max}$, problem (2), $\max\{I(p,\rho):p\in\Delta_N,\langle p,s\rangle\le S\}$, has the same optimal value as (4), $\max\{H(\sigma)-\sum_ip_iH(\rho_i):\sigma=\sum_ip_i\rho_i,p\in\Delta_N,\sigma\in D(H)\}$. If $S<S_{\max}$, (2) has the same optimal value as (5), which adds the constraint $\langle p,s\rangle=S$ to (4).
--
--   Differences from the source:
--   - encoding: optimal values of (2), (4), (5) (maxima) → EReal suprema (−∞ for an empty feasible set); reason: the maxima are attained when feasible; an infeasible budget compares −∞ with −∞ instead of a junk 0
--   - encoding: S_max = min_{p ∈ 𝓕} ⟨p, s⟩ → real infimum over the argmax set; reason: 𝓕 is nonempty and compact (I continuous on Δ_N) and ⟨p, s⟩ ≥ 0, so the infimum is the minimum
--   - encoding: the alphabet {1, …, N} and dim H = M → hypotheses 1 ≤ N, 1 ≤ M; reason: the paper's alphabet and Hilbert space are nonempty (density operators exist only for M ≥ 1)
-- source:
--   D. Sutter, T. Sutter, P. Mohajerin Esfahani and R. Renner, Efficient Approximation of Quantum Channel Capacities, arXiv:1407.8202v1, Lemma 2.2, p. 4

import Definitions.hex_2d.hex_da.Def_SuperaddPerm_QuantumBasics
import Definitions.hex_f7.hex_1f.Def_ShadowTomography_QuantumLB_vnEntropy
import Definitions.hex_99.hex_7b.Def_SutterCapApprox_Basic
import Definitions.hex_90.hex_16.Def_SutterCapApprox_Discrete
import Definitions.hex_8c.hex_9b.Def_SutterCapApprox_Algorithms
open Matrix
open ShadowTomography.QuantumLB (vnEntropy)

set_option autoImplicit false

namespace SutterCapApprox

/-- Lemma 2.2, arXiv:1407.8202v1, p. 4. Let `𝓕 := argmax_{p ∈ Δ_N} I(p, ρ)` and
`S_max := min_{p ∈ 𝓕} ⟨p, s⟩`. If `S ≥ S_max`, problem (2) has the same optimal value as (4);
if `S < S_max`, problem (2) has the same optimal value as (5). Optimal values are `EReal`
suprema (`⊥` for an infeasible program). -/
theorem lemma_2_2 {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M)
    (ρ : Fin N → Matrix (Fin M) (Fin M) ℂ) (hρ : ∀ i, SuperaddPerm.IsDensity (ρ i))
    (s : Fin N → ℝ) (hs : ∀ i, 0 ≤ s i) (S : ℝ) (hS : 0 ≤ S) :
    let argmaxSet : Set (Fin N → ℝ) :=
      {p | p ∈ stdSimplex ℝ (Fin N) ∧ ∀ q ∈ stdSimplex ℝ (Fin N), holevoI ρ q ≤ holevoI ρ p}
    let Smax : ℝ := sInf ((fun p : Fin N → ℝ => ∑ i, p i * s i) '' argmaxSet)
    (Smax ≤ S → capDisc ρ s S = prog4 ρ) ∧ (S < Smax → capDisc ρ s S = prog5 ρ s S) := by sorry

end SutterCapApprox
