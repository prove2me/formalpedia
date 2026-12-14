-- Prove2me | Theorems.hex_2e.hex_69.Thm_GaussRepeaterNoGo_lemma_6
-- name    : GaussRepeaterNoGo.lemma_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T08:47:57.099482+00:00
-- url     : https://prove2.me/theorems/2e692381-380d-55c9-acf9-3b4ca7c7f6d0
-- title:
--   Lemma 6 — after a Gaussian CP map separable across the nodes, the first-to-last-node state is $(\prod_{k=2}^r\gamma_k)^{-1}$-extendable
-- statement:
--   Let $r\ge2$ repeater nodes be linked as follows: for $k=1,\dots,r-1$, node $R_k$ prepares a Gaussian state with an arbitrary QCM on $A_{k+1,k}A_{k+1,k+1}$ (any numbers of modes) and sends $A_{k+1,k+1}$ to $R_{k+1}$ through $\mathcal A_{\gamma_{k+1}}$, $\gamma_{k+1}\in[0,1]$. For any Gaussian CP map separable across the repeater nodes — any finite composition of products of node-local Gaussian channels, homodyne measurements (every outcome) and Gaussian CP maps whose Choi QCM satisfies $\Gamma\ge\bigoplus_k\Gamma_k$ with node-local QCMs $\Gamma_k$, for instance every branch of a GLOCC protocol (Fig. 2) — the output state on the systems held by $R_1$ and $R_r$ is $(\prod_{k=2}^r\gamma_k)^{-1}$-extendable.
--
--   Differences from the source:
--   - encoding: r ≥ 2 nodes R_1..R_r, links k = 1..r−1 with transmissivities γ_2..γ_r → s + 1 nodes with s ≥ 1, links ℓ : Fin s, γ ℓ = γ_{ℓ+2}; reason: index shift only
--   - reading: any Gaussian CP map separable across the repeater nodes (e.g. Fig. 2) → finite compositions (SepReach) of Gaussian channels with X, Y block diagonal by node, homodyne measurements of one mode, and Choi maps with Γ ≥ ⊕_k Γ_k for a node-local QCM ⊕_k Γ_k; reason: Appendix A uses Γ ≥ ⊕_k Γ_k (Werner–Wolf [39]); node-local Gaussian unitaries have no finite Choi QCM, so products of local channels are included separately; every GLOCC branch is such a composition
--   - encoding: the output state on A′_{2,1}A′_{r,r} is (∏γ_k)⁻¹-extendable → FracExt of the principal submatrix of the output QCM on all output modes held by the first node | all output modes held by the last node, with γ = ∏ γ_k; reason: Definition 2 depends only on the QCM; A′_{2,1} and A′_{r,r} are the outputs held by R_1 and R_r; the post-measurement QCM is outcome-independent
-- source:
--   arXiv:2606.05097v2, Lemma 6, p. 4 (proof in Appendix A, pp. 6-7)

import Mathlib
import Definitions.hex_a7.hex_df.Def_GaussEITomo_Phase
import Definitions.hex_4a.hex_09.Def_GaussRepeaterNoGo_FracExt
import Definitions.hex_06.hex_7c.Def_GaussRepeaterNoGo_LinkSetup

open QAlgorithms.Papers.Independent.Support50.P14 (OscillatorCovariance)
open GaussEITomo (IsValidCov)

namespace GaussRepeaterNoGo

/-- arXiv:2606.05097v2, Lemma 6, p. 4 (proof in Appendix A): in the link set-up with `r = s + 1 ≥ 2`
repeater nodes — node `ℓ` prepares a Gaussian state with an arbitrary QCM `V ℓ` on
`A_{ℓ+2,ℓ+1} A_{ℓ+2,ℓ+2}` (any numbers of modes) and sends `A_{ℓ+2,ℓ+2}` to node `ℓ + 1` through
`A_{γ ℓ}`, `γ ℓ ∈ [0, 1]` — for any Gaussian CP map separable across the repeater nodes, the output
state on the systems of the first and the last node is `(∏_ℓ γ ℓ)⁻¹`-extendable (the paper's
`(∏_{k=2}^r γ_k)⁻¹`). The map ranges over all finite compositions of products of node-local
Gaussian channels, homodyne measurements (every outcome) and Gaussian CP maps whose Choi QCM
satisfies `Γ ≥ ⊕_k Γ_k` with node-local QCMs `Γ_k`; every branch of a GLOCC protocol is one. -/
theorem lemma_6 (s : ℕ) (hs : 1 ≤ s) (n m : Fin s → ℕ)
    (V : ∀ ℓ, OscillatorCovariance (Fin (n ℓ) ⊕ Fin (m ℓ))) (hV : ∀ ℓ, IsValidCov (V ℓ))
    (γ : Fin s → ℝ) (hγ : ∀ ℓ, 0 ≤ γ ℓ ∧ γ ℓ ≤ 1)
    {O : Type} [Fintype O] [DecidableEq O] (own : O → Fin (s + 1)) (W : OscillatorCovariance O)
    (hW : SepReach (linkOwner (n := n) (m := m)) (linkQCM γ V) O own W) :
    FracExt (nodePairQCM own 0 (Fin.last s) W) (∏ ℓ, γ ℓ) := by sorry

end GaussRepeaterNoGo
