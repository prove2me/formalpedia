-- Prove2me | Theorems.hex_22.hex_64.Thm_PrivCapNonAdd_proposition_5
-- name    : PrivCapNonAdd.proposition_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:36:16.030537+00:00
-- url     : https://prove2.me/theorems/22640471-61fc-5f06-ac08-bc8e4dac4544
-- title:
--   Proposition 5 — if $I(J_1^k;A_2B_3|B_0)<4\log|E|$ then $H(B_1B_2B_3|B_0)>H(B_2B_3)+\log|E|-\delta(k)$
-- statement:
--   Let $\mathcal N=\operatorname{Tr}_EV(\cdot)V^\dagger$ for an isometry $V:A_2\to B_2\otimes E$, let $k\ge1$, and let $\mathcal E$ be a channel from $A_3$ to $B_3$, possibly with a classical label output. Consider the joint channel $\mathcal T^k_{\mathcal N}\otimes\mathcal E$ with input state $\phi^{A_1A_2A_3}$ and $\sigma^{A_1A_2B_3}=(\mathrm{id}_{A_1A_2}\otimes\mathcal E)\phi$. If $I(J_1^k;A_2B_3\mid B_0)<4\log_2|E|$, then
--   $$H(B_1B_2B_3\mid B_0)\ >\ H(B_2B_3)+\log_2|E|-\delta(k),\qquad\delta(k)=\frac1k(5+4\log_2|E|).$$
--
--   Differences from the source:
--   - reading: any integer k → k : ℕ+ (k ≥ 1); reason: δ(k) = (5 + 4 log|E|)/k and the k registers A11, …, A1k need k ≥ 1
--   - generalization: an arbitrary channel 𝓔 with input A3 and output B3 → 𝓔 any valid LChannel (a channel with a classical label output, e.g. T^{k'}_{N'} or a tensor product of such); reason: the induction from (8) to the capacity bound needs 𝓔 = (T^k_N)^{⊗(n-1)}; an ordinary channel is the special case LChannel.ofIso of its Stinespring isometry
--   - reading: channels with a classical output, e.g. the label [U] of T^k_N realized as mutually orthogonal states (p. 5); quantities conditional on B0 are averages over its classical values (p. 6) → LChannel: a probability space (Ω, μ) with a measurable family ω ↦ V_ω of Stinespring isometries into B ⊗ E (one finite environment E; the environment also holds the label); every label-conditional entropy, Holevo, private and coherent information is the μ-average of the quantity at fixed ω; reason: the label of T^k_N is a Haar unitary, a continuum, so the paper's [U] is modelled as a measured classical register; for finitely many label values this is the usual cq output; an ordinary channel is LChannel.ofIso (one label value)
--   - reading: H(B2B3) and H_{φ_j(U0)}(B2B3), entropies of the B2B3 output (not conditioned on B0) → the output entropy of N ⊗ 𝓔 on Tr_{A1} φ (resp. on φ_j(U0)), averaged over the label of 𝓔 when 𝓔 has one; reason: the B2B3 marginal of the output of T^k_N ⊗ 𝓔 on φ is (N ⊗ 𝓔)(φ^{A2A3}) for every U; for a labelled 𝓔 its label is conditioned on throughout, as for B0
--   - encoding: A1 = A11 ⊗ … ⊗ A1k, each A1ℓ of dimension |E|^2 with a fixed computational basis {|j⟩}, j = 1, …, |E|^2 → CtrlReg k e = Fin k → e × e, the computational basis indexed by e × e, registers indexed 0, …, k−1; reason: relabelling of a basis of the same dimension c = |E|^{2k}; the Weyl operator W_j is indexed by the same j ∈ E × E
-- source:
--   K. Li, A. Winter, X. Zou, G.-C. Guo, The private capacity of quantum channels is not additive, arXiv:0903.4308v2, Proposition 5, p. 6

import Mathlib
import Definitions.hex_4a.hex_cc.Def_PrivCapNonAdd_Basic
import Definitions.hex_ff.hex_8d.Def_PrivCapNonAdd_LChannel
import Definitions.hex_04.hex_23.Def_PrivCapNonAdd_Gadget

open Matrix MeasureTheory Filter Topology
open scoped ComplexOrder

namespace PrivCapNonAdd

/-- arXiv:0903.4308v2, Proposition 5 (p. 6): for the joint channel `𝒯^k_𝒩 ⊗ 𝓔` (`𝒩 = Tr_E V(·)V†`,
`k ≥ 1`, `𝓔` any channel, possibly with a classical label output) with input state `φ^{A1A2A3}` and
`σ^{A1A2B3} = (id_{A1A2} ⊗ 𝓔)φ`: if `I(J_1^k; A2B3|B0) < 4 log₂|E|` then
`H(B1B2B3|B0) > H(B2B3) + log₂|E| − δ(k)`, `δ(k) = (5 + 4 log₂|E|)/k`. -/
theorem proposition_5 {a2 b e a3 b3 : Type} [Fintype a2] [DecidableEq a2] [Fintype b]
    [DecidableEq b] [Fintype e] [DecidableEq e] [Fintype a3] [DecidableEq a3] [Fintype b3]
    [DecidableEq b3] (V : Matrix (b × e) a2 ℂ) (hV : IsIsometry V) (k : ℕ+)
    (𝓔 : LChannel a3 b3) (h𝓔 : 𝓔.IsValid)
    (φ : Matrix ((CtrlReg k e × a2) × a3) ((CtrlReg k e × a2) × a3) ℂ) (hφ : IsDensity φ)
    (hI : gadgetMutJQ 𝓔 Finset.univ φ < 4 * Real.logb 2 (Fintype.card e)) :
    ((LChannel.ofIso V).tensor 𝓔).condEnt (traceA1 φ) + Real.logb 2 (Fintype.card e) - deltaK e k <
      ((gadget V k).tensor 𝓔).condEnt φ := by sorry

end PrivCapNonAdd
