-- Prove2me | Theorems.hex_01.hex_c7.Thm_RenyiNonaddAllP_theorem_III_1
-- name    : RenyiNonaddAllP.theorem_III_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:15:28.22149+00:00
-- url     : https://prove2.me/theorems/01c7b9ac-fac6-5c8e-ba0a-66c13a3c540f
-- title:
--   Theorem III.1: almost surely $d_H^{(1)}(\Phi_n(D_n),K_{k,t})\to0$
-- statement:
--   Fix an integer $k\ge2$ and $t\in(1/k^2,1)$, and let $P_n$ be independent Haar-random projections of ranks $d_n$ on $\mathbb C^n\otimes\mathbb C^k$ with $d_n/(kn)\to t$ (19), $\Phi_n$ the channel (20). Almost surely the trace-norm Hausdorff distance (24) between the output set $\Phi_n(D_n)$ and $K_{k,t}$ of (21)-(22) tends to $0$.
--
--   Differences from the source:
--   - encoding: for each n, P_n an independent Haar-distributed projection of rank d_n on C^n ⊗ C^k (P = U P_0 U*, U Haar), d_n/(kn) → t → HaarProjSeq Ω μ k t (P n : Ω → Matrix (Fin n × Fin k) (Fin n × Fin k) ℂ measurable, law = push-forward of the normalized Haar measure haarU under U ↦ U P₀ U* for some rank-d_n projection P₀, 1 ≤ d_n ≤ nk for n ≥ 1, d_n/(kn) → t) with M.Indep (iIndepFun), quantified over every probability space; reason: the law of U P₀ U* does not depend on P₀, so "some P₀" equals "a fixed P₀"; quantifying over every model is the paper's "almost surely" for any realization of the sequence; n = 0 (the zero space) carries no condition and does not affect limits
--   - encoding: Φ_n(ρ) = Tr_A[P_n(P_{A,n}^{-1/2} ρ^T P_{A,n}^{-1/2} ⊗ I_k)], considered for n such that P_{A,n} is invertible → projChannel (P n ω) for every n, with P_A^{-1/2} := spectral calculus of x ↦ (√x)⁻¹ (eigenvalue 0 ↦ 0); reason: by Lemma II.2 and t > 1/k², almost surely P_{A,n} is invertible for all large n, where the two definitions agree; limits in n are unaffected
--   - encoding: Λ_{k,t} = {u/Σu : u ∈ D_{k,t}} → Lam k t requires Σ_i u_i > 0; reason: the quotient is undefined at Σu = 0; for t > 1/k² no u ∈ D_{k,t} has Σu = 0, so nothing is removed in the paper's range; asymptotic statements only see large k
-- source:
--   D. Leung, B. Lovitz, I. Nechita and P. Wu, arXiv:2607.15210v2, Theorem III.1, p. 7 (PDF 7)

import Mathlib
import Definitions.hex_2d.hex_da.Def_SuperaddPerm_QuantumBasics
import Definitions.hex_98.hex_ef.Def_QAdvFew_PoQOracle_Supplement_haarU
import Definitions.hex_3a.hex_64.Def_QFairEx_kronMap
import Definitions.hex_ed.hex_6f.Def_RenyiNonaddAllP_Basic
import Definitions.hex_ab.hex_d4.Def_RenyiNonaddAllP_RandomModel
import Definitions.hex_60.hex_ea.Def_RenyiNonaddAllP_Bodies
import Definitions.hex_60.hex_ff.Def_RenyiNonaddAllP_Antisym
import Definitions.hex_c4.hex_63.Def_RenyiNonaddAllP_FreeProb
import Definitions.hex_a6.hex_73.Def_RenyiNonaddAllP_Certificate

namespace RenyiNonaddAllP

open Matrix MeasureTheory Filter Topology Asymptotics
open scoped Kronecker ComplexOrder

/-- **Theorem III.1** (arXiv:2607.15210v2, p. 7). Fix `k ≥ 2`, `t ∈ (1/k², 1)` and a Section-III
model. Almost surely `d_H^{(1)}(Φ_n(D_n), K_{k,t}) → 0`. -/
theorem theorem_III_1 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (k : ℕ) (hk : 2 ≤ k) (t : ℝ) (ht1 : 1 / (k : ℝ) ^ 2 < t) (ht2 : t < 1)
    (M : HaarProjSeq Ω μ k t) (hind : M.Indep) :
    ∀ᵐ ω ∂μ, Tendsto
      (fun n => hausdorff1 (projChannel (M.P n ω) '' {ρ | SuperaddPerm.IsDensity ρ}) (Kkt k t))
      atTop (𝓝 0) := by sorry

end RenyiNonaddAllP
