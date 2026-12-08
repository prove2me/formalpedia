-- Prove2me | Theorems.hex_2c.hex_85.Thm_RenyiNonaddAllP_proposition_A_4
-- name    : RenyiNonaddAllP.proposition_A_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:17:20.948487+00:00
-- url     : https://prove2.me/theorems/2c85bc63-ce8c-560d-8100-90e57d6d2403
-- title:
--   Proposition A.4: a.s. $\frac1{nk}\operatorname{Tr}J_n^2\to\frac{k^4-(1+t)k^2+1}{k^2(k^4t-2k^2t+1)}$
-- statement:
--   Under the assumptions of Theorem IV.1, almost surely
--   $$\frac1{nk}\operatorname{Tr}J_n^2\to\frac{k^4-(1+t)k^2+1}{k^2(k^4t-2k^2t+1)}.\qquad(105)$$
--
--   Differences from the source:
--   - encoding: for each n, P_n an independent Haar-distributed projection of rank d_n on C^n ⊗ C^k (P = U P_0 U*, U Haar), d_n/(kn) → t → HaarProjSeq Ω μ k t (P n : Ω → Matrix (Fin n × Fin k) (Fin n × Fin k) ℂ measurable, law = push-forward of the normalized Haar measure haarU under U ↦ U P₀ U* for some rank-d_n projection P₀, 1 ≤ d_n ≤ nk for n ≥ 1, d_n/(kn) → t) with M.Indep (iIndepFun), quantified over every probability space; reason: the law of U P₀ U* does not depend on P₀, so "some P₀" equals "a fixed P₀"; quantifying over every model is the paper's "almost surely" for any realization of the sequence; n = 0 (the zero space) carries no condition and does not affect limits
--   - encoding: Φ_n(ρ) = Tr_A[P_n(P_{A,n}^{-1/2} ρ^T P_{A,n}^{-1/2} ⊗ I_k)], considered for n such that P_{A,n} is invertible → projChannel (P n ω) for every n, with P_A^{-1/2} := spectral calculus of x ↦ (√x)⁻¹ (eigenvalue 0 ↦ 0); reason: by Lemma II.2 and t > 1/k², almost surely P_{A,n} is invertible for all large n, where the two definitions agree; limits in n are unaffected
--   - encoding: real limit of (1/(nk)) Tr J_n² → limit in ℂ of the complex trace; reason: Tr J_n² is real for Hermitian J_n; stating the limit in ℂ also controls the (zero) imaginary part
-- source:
--   D. Leung, B. Lovitz, I. Nechita and P. Wu, arXiv:2607.15210v2, Proposition A.4, p. 18 (PDF 18)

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

/-- **Proposition A.4** (Asymptotic second moments; arXiv:2607.15210v2, p. 18). Under the assumptions
of Theorem IV.1, almost surely `(1/(nk)) Tr J_n² → (k⁴ − (1+t)k² + 1)/(k²(k⁴t − 2k²t + 1))` (105). -/
theorem proposition_A_4 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (k : ℕ) (hk : 2 ≤ k) (t : ℝ) (ht1 : 1 / (k : ℝ) ^ 2 < t) (ht2 : t < 1)
    (M : HaarProjSeq Ω μ k t) (hind : M.Indep) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => (((n : ℂ) * (k : ℂ)))⁻¹ *
        (normChoi (M.P n ω) * normChoi (M.P n ω)).trace) atTop
      (𝓝 ((((k : ℝ) ^ 4 - (1 + t) * (k : ℝ) ^ 2 + 1) /
        ((k : ℝ) ^ 2 * ((k : ℝ) ^ 4 * t - 2 * (k : ℝ) ^ 2 * t + 1)) : ℝ) : ℂ)) := by sorry

end RenyiNonaddAllP
