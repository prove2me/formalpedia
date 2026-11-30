-- Prove2me | Theorems.hex_0d.hex_5b.Thm_nCT_tao_norm_convergence
-- name    : nCT.tao_norm_convergence
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T03:31:14.235827+00:00
-- url     : https://prove2.me/theorems/0d5bbbed-67cc-5c54-8d30-5ad24bb01ac5
-- title:
--   n CT: tao norm convergence
-- statement:
--   **Tao's norm-convergence theorem**
--
--   Let $n\ge 1$ be an integer.
--   Let $(X,\Sigma,\mu)$ be a probability space,
--   let $(T_j)_{j\in [n)}$ be an $n$-tuple of mutually commuting invertible measure
--   preserving transformations on $X$,
--   and let $\mathbf{f}=(f_j)_{j\in [n)}$ be an $n$-tuple
--   of complex-valued measurable functions on $X$
--   such that $\|f_j\|_{L^{\infty}(X)}<\infty$ for all $j\in[n)$.
--
--   Then $M_{N} (\mathbf{f})$ converges in $L^2(X)$ as $N\to\infty$.
--   In other words, there exists a measurable, complex-valued function $g$ on $X$
--   with $\|g\|_{L^2(X)}<\infty$ and
--   $$\lim_{N\to\infty} \|M_{N} (\mathbf{f}) - g\|_{L^2(X)} \longrightarrow 0.$$
--
--   *Notes:* 1. This is Theorem 1.1 of Tao's paper arXiv:0707.1117 written in our notation.
--   It follows directly from `nCT.main_ergodic_theorem` for $n\ge 2$. For $n=1$ it is
--   the classical mean ergodic theorem, which is contained in mathlib.
--
--   2. This Lean formulation also includes the trivial case `n = 0`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Theorems.lean#L100-L108
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Theorems.lean#L100-L108

module
public import Definitions.hex_0a.hex_fb.Def_LeanNct_Defs
public import Definitions.hex_a2.hex_9a.Def_LeanNct_Auto_RealToErgodic
public import Definitions.hex_cc.hex_4e.Def_LeanNct_Auto_Tao
public import Definitions.hex_3a.hex_f0.Def_LeanNct_Theorems
public import Theorems.hex_0b.hex_86.Thm_Auto_tao_norm_convergence

set_option autoImplicit true
@[expose] public section
open nCT
public section
noncomputable section
open MeasureTheory Set ENNReal Filter
open scoped SchwartzMap Topology
variable {n : ℕ}
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

theorem nCT.tao_norm_convergence
    {n : ℕ} [IsProbabilityMeasure μ]
    {T : Fin n → X → X} (hT : ∀ i, MeasurePreserving (T i) μ μ)
    (hT' : ∀ i j x, T i (T j x) = T j (T i x))
    (hT'' : ∀ i, Function.Bijective (T i))
    {f : Fin n → X → ℂ} (hf : ∀ i, MemLp (f i) ∞ μ) :
    ∃ g : X → ℂ, MemLp g 2 μ ∧
      Tendsto (fun N ↦ eLpNorm (nCT.multipleErgodicAverage f T N - g) 2 μ) atTop (𝓝 0) := by sorry
