-- Prove2me | Theorems.hex_39.hex_27.Thm_PrivCapNonAdd_ic_identity
-- name    : PrivCapNonAdd.ic_identity
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:36:23.676785+00:00
-- url     : https://prove2.me/theorems/39271ef9-9c23-5672-ba8f-e301bd81223e
-- title:
--   Coherent information of $\mathcal T^k_{\mathcal N}\otimes\mathcal A$ at $\Phi\otimes\rho$: $I_c=\frac12[H(\rho)+H(\mathcal N(\rho))-H((\mathrm{id}\otimes\mathcal N)\varphi)]$ (p. 3)
-- statement:
--   Let $\mathcal N=\operatorname{Tr}_EV(\cdot)V^\dagger$, $k\ge1$, and let $\mathcal A$ be the 50% erasure channel of input dimension $c=|E|^{2k}$. Let $\rho$ be a state on $A_2$ with purification $|\varphi\rangle^{AA_2}$, and let $\Phi^{A_1C}$ be the maximally entangled state of dimension $c\times c$. For the input $\sigma^{A_1A_2C}=\Phi^{A_1C}\otimes\rho^{A_2}$ of $\mathcal T^k_{\mathcal N}\otimes\mathcal A$:
--
--   * in the erased branch, $I_c^{\text{erased}}=H(\mathcal N(\rho))-H((\mathrm{id}\otimes\mathcal N)|\varphi\rangle\langle\varphi|^{AA_2})$;
--   * in the non-erased branch, $I_c^{\text{not-erased}}=H(\rho^{A_2})$;
--   * $I_c(\sigma,\mathcal T^k_{\mathcal N}\otimes\mathcal A)=\tfrac12(I_c^{\text{erased}}+I_c^{\text{not-erased}})=\tfrac12\big[H(\rho)+H(\mathcal N(\rho))-H((\mathrm{id}\otimes\mathcal N)\varphi)\big]$.
--
--   All quantities are conditional on $B_0$, i.e. averaged over the Haar unitary.
--
--   Differences from the source:
--   - reading: any integer k → k : ℕ+ (k ≥ 1); reason: δ(k) = (5 + 4 log|E|)/k and the k registers A11, …, A1k need k ≥ 1
--   - reading: channels with a classical output, e.g. the label [U] of T^k_N realized as mutually orthogonal states (p. 5); quantities conditional on B0 are averages over its classical values (p. 6) → LChannel: a probability space (Ω, μ) with a measurable family ω ↦ V_ω of Stinespring isometries into B ⊗ E (one finite environment E; the environment also holds the label); every label-conditional entropy, Holevo, private and coherent information is the μ-average of the quantity at fixed ω; reason: the label of T^k_N is a Haar unitary, a continuum, so the paper's [U] is modelled as a measured classical register; for finitely many label values this is the usual cq output; an ordinary channel is LChannel.ofIso (one label value)
--   - encoding: A1 = A11 ⊗ … ⊗ A1k, each A1ℓ of dimension |E|^2 with a fixed computational basis {|j⟩}, j = 1, …, |E|^2 → CtrlReg k e = Fin k → e × e, the computational basis indexed by e × e, registers indexed 0, …, k−1; reason: relabelling of a basis of the same dimension c = |E|^{2k}; the Weyl operator W_j is indexed by the same j ∈ E × E
--   - reading: the 50% erasure channel A of input dimension c (output: C and the erasure flag D) → erasure c c0: ρ ↦ ½ ρ ⊗ |0⟩⟨0|_D + ½ |c0⟩⟨c0|_C ⊗ |1⟩⟨1|_D, output C ⊗ D with D = ℂ^2; reason: the paper names the quantum output C and the flag D (p. 3); the usual (c+1)-dimensional erasure output is isometric to this one, with the same capacities
--   - generalization: a fixed erased state → every erased state c0 ∈ C (a computational basis vector); reason: the paper's choice |0⟩ is one instance; the statement holds for each choice
--   - encoding: I_c^erased = H(B2) − H(AB2) and I_c^not-erased = H(B1B2) − H(AB1B2), with the purifying system A of ρ, and I_c = H(B1B2CD|B0) − H(AB1B2CD|B0) → each branch value is ∫ [H(2·output block f) − H(2·environment block f)] dU over the erasure-flag blocks (f = 1 erased, f = 0 not erased), and I_c is cohInfo, the averaged output minus environment entropy; reason: for each U and flag value the state of A, the output and the environment is pure, so the environment's entropy equals that of A with the output; the paper's own reductions (decoupling of B0 C, D, B1) give its expressions
--   - encoding: a purification |φ⟩^{AA2} of ρ → the canonical purification of ρ (reference A a copy of A2), inside mutualInfoChannel; reason: H((id ⊗ N)φ) is the same for every purification (two purifications differ by an isometry on the reference)
-- source:
--   K. Li, A. Winter, X. Zou, G.-C. Guo, The private capacity of quantum channels is not additive, arXiv:0903.4308v2, Coherent-information identity (p. 3, before Eq. (9)), p. 3

import Mathlib
import Definitions.hex_4a.hex_cc.Def_PrivCapNonAdd_Basic
import Definitions.hex_ff.hex_8d.Def_PrivCapNonAdd_LChannel
import Definitions.hex_04.hex_23.Def_PrivCapNonAdd_Gadget

open Matrix MeasureTheory Filter Topology
open scoped ComplexOrder

namespace PrivCapNonAdd

/-- arXiv:0903.4308v2, p. 3 (before Eq. (9)): for `k ≥ 1`, a state `ρ` on `A2` with purification
`φ^{AA2}`, the maximally entangled state `Φ^{A1C}` of dimension `c × c` (`c = |E|^{2k}`) and the
input `σ = Φ^{A1C} ⊗ ρ^{A2}` of `𝒯^k_𝒩 ⊗ 𝒜`: the coherent information in the erased branch is
`I_c^{erased} = H(𝒩(ρ)) − H((id ⊗ 𝒩)φ)`, in the non-erased branch `I_c^{not-erased} = H(ρ)`,
`I_c(σ, 𝒯^k_𝒩 ⊗ 𝒜) = ½(I_c^{erased} + I_c^{not-erased}) = ½[H(ρ) + H(𝒩(ρ)) − H((id ⊗ 𝒩)φ)]`. -/
theorem ic_identity {a2 b e : Type} [Fintype a2] [DecidableEq a2] [Fintype b] [DecidableEq b]
    [Fintype e] [DecidableEq e] (V : Matrix (b × e) a2 ℂ) (hV : IsIsometry V) (k : ℕ+)
    (c₀ : CtrlReg k e) (ρ : Matrix a2 a2 ℂ) (hρ : IsDensity ρ) :
    branchCohInfo V k c₀ (maxEntInput ρ) 1 =
        entropy (channelOf V ρ) - entropy (idTensor a2 (channelOf V) (purification ρ)) ∧
      branchCohInfo V k c₀ (maxEntInput ρ) 0 = entropy ρ ∧
      ((gadget V k).tensor (erasure (CtrlReg k e) c₀)).cohInfo (maxEntInput ρ) =
        (branchCohInfo V k c₀ (maxEntInput ρ) 1 + branchCohInfo V k c₀ (maxEntInput ρ) 0) / 2 ∧
      ((gadget V k).tensor (erasure (CtrlReg k e) c₀)).cohInfo (maxEntInput ρ) =
        mutualInfoChannel (channelOf V) ρ / 2 := by sorry

end PrivCapNonAdd
