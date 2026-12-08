-- Prove2me | Theorems.hex_31.hex_d5.Thm_PrivCapNonAdd_eq_11
-- name    : PrivCapNonAdd.eq_11
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:36:12.440194+00:00
-- url     : https://prove2.me/theorems/31d55904-91fa-5733-9b6d-72eace3f2064
-- title:
--   Eq. (11) — if $Q_E(\mathcal N)>C(\mathcal N)$, then for large $k$: $P(\mathcal T\otimes\mathcal A)\ge Q(\mathcal T\otimes\mathcal A)>P(\mathcal T)\ge Q(\mathcal T)$, $\mathcal T=\mathcal T^k_N$
-- statement:
--   Let $\mathcal N=\operatorname{Tr}_EV(\cdot)V^\dagger$ be a channel with
--   $$Q_E(\mathcal N)>C(\mathcal N)\qquad(10).$$
--   Then for all sufficiently large $k$, with $\mathcal A$ the 50% erasure channel of input dimension $c=|E|^{2k}$,
--   $$P(\mathcal T^k_{\mathcal N}\otimes\mathcal A)\ \ge\ Q(\mathcal T^k_{\mathcal N}\otimes\mathcal A)\ >\ P(\mathcal T^k_{\mathcal N})\ \ge\ Q(\mathcal T^k_{\mathcal N})\qquad(11),$$
--   and moreover $Q(\mathcal T^k_{\mathcal N}\otimes\mathcal A)>C(\mathcal T^k_{\mathcal N})\ge P(\mathcal T^k_{\mathcal N})$. Since $P(\mathcal A)=Q(\mathcal A)=0$, this exhibits the non-additivity of the private capacity and of the quantum capacity.
--
--   Differences from the source:
--   - generalization: P(T⊗A) ≥ Q(T⊗A) > P(T) ≥ Q(T) (11) → the printed chain together with Q(T⊗A) > C(T) and C(T) ≥ P(T); reason: the abstract and the Conclusion state that the quantum capacity of the tensor product exceeds the classical capacity of the single channel; the extra links imply the printed strict link
--   - encoding: for sufficiently large k → ∃ k0 : ℕ+, ∀ k ≥ k0, with the erasure channel of input dimension c = |E|^{2k} chosen for each k; reason: the usual meaning of 'for sufficiently large k'; A depends on k through c
--   - reading: channels with a classical output, e.g. the label [U] of T^k_N realized as mutually orthogonal states (p. 5); quantities conditional on B0 are averages over its classical values (p. 6) → LChannel: a probability space (Ω, μ) with a measurable family ω ↦ V_ω of Stinespring isometries into B ⊗ E (one finite environment E; the environment also holds the label); every label-conditional entropy, Holevo, private and coherent information is the μ-average of the quantity at fixed ω; reason: the label of T^k_N is a Haar unitary, a continuum, so the paper's [U] is modelled as a measured classical register; for finitely many label values this is the usual cq output; an ordinary channel is LChannel.ofIso (one label value)
--   - reading: the 50% erasure channel A of input dimension c (output: C and the erasure flag D) → erasure c c0: ρ ↦ ½ ρ ⊗ |0⟩⟨0|_D + ½ |c0⟩⟨c0|_C ⊗ |1⟩⟨1|_D, output C ⊗ D with D = ℂ^2; reason: the paper names the quantum output C and the flag D (p. 3); the usual (c+1)-dimensional erasure output is isometric to this one, with the same capacities
--   - generalization: a fixed erased state → every erased state c0 ∈ C (a computational basis vector); reason: the paper's choice |0⟩ is one instance; the statement holds for each choice
--   - reading: Q_E(N), the entanglement-assisted quantum capacity of N [21] → QE: the BSST formula max_ρ ½[H(ρ) + H(N(ρ)) − H((id ⊗ N)φ_ρ)] with the canonical purification φ_ρ; reason: the paper uses Q_E only through this formula, quoted from [21] on p. 3; the operational theorem of [21] is not part of the mission
--   - encoding: max over finite ensembles {p_i, ρ_i} (χ, P^(1)) or over states ρ (Q^(1), Q_E) → sSup of the set of attained values (sSup of a nonempty set bounded above by log2 of the output dimension); reason: the maximum, where attained, is the supremum; no default value of sSup enters, since each set is nonempty for a nonzero input space and bounded above
--   - encoding: C = lim_n χ(N^{⊗n})/n, P = lim_n P^(1)(N^{⊗n})/n, Q = lim_n Q^(1)(N^{⊗n})/n (Eqs. (2)–(4)) → capC, capP, capQ: the supremum over n ≥ 1 of the same ratios; reason: each single-letter quantity is superadditive on tensor powers (product ensembles), so by Fekete's lemma the limit exists and equals the supremum; the statement never uses the default value of a limit
--   - encoding: A1 = A11 ⊗ … ⊗ A1k, each A1ℓ of dimension |E|^2 with a fixed computational basis {|j⟩}, j = 1, …, |E|^2 → CtrlReg k e = Fin k → e × e, the computational basis indexed by e × e, registers indexed 0, …, k−1; reason: relabelling of a basis of the same dimension c = |E|^{2k}; the Weyl operator W_j is indexed by the same j ∈ E × E
-- source:
--   K. Li, A. Winter, X. Zou, G.-C. Guo, The private capacity of quantum channels is not additive, arXiv:0903.4308v2, Eq. (11), p. 3

import Mathlib
import Definitions.hex_4a.hex_cc.Def_PrivCapNonAdd_Basic
import Definitions.hex_ff.hex_8d.Def_PrivCapNonAdd_LChannel
import Definitions.hex_04.hex_23.Def_PrivCapNonAdd_Gadget

open Matrix MeasureTheory Filter Topology
open scoped ComplexOrder

namespace PrivCapNonAdd

/-- arXiv:0903.4308v2, Eq. (11) (p. 3): for every channel `𝒩 = Tr_E V(·)V†` with
`Q_E(𝒩) > C(𝒩)` (10), for all sufficiently large `k`, with `𝒜` the 50% erasure channel of input
dimension `c = |E|^{2k}`:
`P(𝒯^k_𝒩 ⊗ 𝒜) ≥ Q(𝒯^k_𝒩 ⊗ 𝒜) > P(𝒯^k_𝒩) ≥ Q(𝒯^k_𝒩)`, and moreover
`Q(𝒯^k_𝒩 ⊗ 𝒜) > C(𝒯^k_𝒩) ≥ P(𝒯^k_𝒩)`. -/
theorem eq_11 {a2 b e : Type} [Fintype a2] [DecidableEq a2] [Fintype b] [DecidableEq b]
    [Fintype e] [DecidableEq e] (V : Matrix (b × e) a2 ℂ) (hV : IsIsometry V)
    (hgap : (LChannel.ofIso V).capC < QE (channelOf V)) :
    ∃ k₀ : ℕ+, ∀ k : ℕ+, k₀ ≤ k → ∀ c₀ : CtrlReg k e,
      ((gadget V k).tensor (erasure (CtrlReg k e) c₀)).capQ ≤
          ((gadget V k).tensor (erasure (CtrlReg k e) c₀)).capP ∧
        (gadget V k).capP < ((gadget V k).tensor (erasure (CtrlReg k e) c₀)).capQ ∧
        (gadget V k).capQ ≤ (gadget V k).capP ∧
        (gadget V k).capC < ((gadget V k).tensor (erasure (CtrlReg k e) c₀)).capQ ∧
        (gadget V k).capP ≤ (gadget V k).capC := by sorry

end PrivCapNonAdd
