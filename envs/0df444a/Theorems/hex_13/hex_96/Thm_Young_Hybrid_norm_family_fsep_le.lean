-- Prove2me | Theorems.hex_13.hex_96.Thm_Young_Hybrid_norm_family_fsep_le
-- name    : Young.Hybrid.norm_family_fsep_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:57:46.721067+00:00
-- url     : https://prove2.me/theorems/1396c37b-d1ed-5601-be19-5c83a8d3dd35
-- title:
--   The separated family bound with the height shift
-- statement:
--   **The separated family bound with the height shift.** If $f(u, v) = \int  c(z) ((u_1/u_2)^{i\tau } \psi _\sigma (u)) \bar{((v_1/v_2)^{i\tau } \psi '_\sigma (v))} F(z) dz$ with $z = \sigma  + i\eta $, $\tau  = c\eta $, $|c(z)| \le  1$, unimodular $\psi , \psi '$ and $|F(z)| \le  \mu  (1+|\sigma |)^{-2} (1+|\eta |)^{-2}$, and $\Delta (R, \ell , 2s, N) \le  D$ with $s \ge  max(4T, c)$, then the $\chi $-family of bilinear forms with the weight $ŵ_T(L) f(u, v)$ is at most $K \cdot  64 B \mu  I (T/c) \cdot  D (\|A\|^2 + \|A'\|^2)/2$, $I = \int  (1+|\sigma |)^{-2}$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `SInftyFam`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/SInftyFam.lean#L113-L258

import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_77.hex_1b.Def_Young_Hybrid_Averaging
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_fd.hex_50.Def_Young_Hybrid_CharDetect
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_39.hex_73.Def_Young_Hybrid_ConductorSplit
import Definitions.hex_24.hex_2e.Def_Young_Hybrid_Delta2
import Definitions.hex_35.hex_1b.Def_Young_Hybrid_DeltaSep
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_bd.hex_fd.Def_Young_Hybrid_DyadicPartition
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_9d.hex_07.Def_Young_Hybrid_GcdParam
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_ca.hex_40.Def_Young_Hybrid_Lemma54
import Definitions.hex_ce.hex_b9.Def_Young_Hybrid_MellinShift
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_fc.hex_57.Def_Young_Hybrid_Prop53Bound
import Definitions.hex_87.hex_f8.Def_Young_Hybrid_Prop53Chars
import Definitions.hex_b0.hex_f8.Def_Young_Hybrid_Prop53Expand
import Definitions.hex_5e.hex_7c.Def_Young_Hybrid_Prop53Regroup
import Definitions.hex_15.hex_24.Def_Young_Hybrid_Prop53Sep
import Definitions.hex_7e.hex_d8.Def_Young_Hybrid_Prop53Shift
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_ff.hex_34.Def_Young_Hybrid_SInfty
import Definitions.hex_32.hex_fa.Def_Young_Hybrid_SInftyDetect
import Definitions.hex_64.hex_d3.Def_Young_Hybrid_SInftyDual
import Definitions.hex_70.hex_57.Def_Young_Hybrid_SInftyFam
import Definitions.hex_85.hex_5f.Def_Young_Hybrid_SInftyLine
import Definitions.hex_b2.hex_96.Def_Young_Hybrid_SInftyMainShift
import Definitions.hex_04.hex_fe.Def_Young_Hybrid_SInftyPrim
import Definitions.hex_f8.hex_1c.Def_Young_Hybrid_SInftyReduce
import Definitions.hex_7b.hex_d0.Def_Young_Hybrid_SInftySep
import Definitions.hex_26.hex_94.Def_Young_Hybrid_Separation
import Definitions.hex_8b.hex_34.Def_Young_Hybrid_ShiftT
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Definitions.hex_0f.hex_74.Def_Young_Hybrid_WHatDecay
import Definitions.hex_42.hex_25.Def_Young_Hybrid_WeightBil
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Mathlib

open Finset MeasureTheory Filter
open scoped ComplexConjugate
open Young
open Young.Hybrid
open scoped Classical

theorem Young.Hybrid.norm_family_fsep_le (w : YWeight) {T B : ℝ} (hT : 0 < T) (hB : ∀ x, w.w x ≤ B)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (R N : ℝ) (κ : ℕ → ℂ) {K : ℝ} (hκ : ∀ c, ‖κ c‖ ≤ K)
    (A A' : ℕ × ℕ → ℂ) (F : ℂ → ℂ) (hFm : Measurable F) {μ : ℝ}
    (hFb : ∀ z : ℂ, ‖F z‖ ≤ μ * ((1 + |z.re|) ^ 2)⁻¹ * ((1 + |z.im|) ^ 2)⁻¹)
    (cw : ℂ → ℂ) (hcw : ∀ z, ‖cw z‖ ≤ 1) (ψ ψ' : ℝ → ℕ × ℕ → ℂ)
    (hψ : ∀ σ u, ‖ψ σ u‖ = 1) (hψ' : ∀ σ v, ‖ψ' σ v‖ = 1) {c : ℝ} (hc : 0 < c)
    (hint : ∀ u v, Integrable fun z : ℂ ↦ cw z * ((eitPair (c * z.im) u * ψ z.re u) *
      conj (eitPair (c * z.im) v * ψ' z.re v)) * F z)
    (f : ℕ × ℕ → ℕ × ℕ → ℂ)
    (hf : ∀ u ∈ pairs N, ∀ v ∈ pairs N, f u v = ∫ z : ℂ, cw z * ((eitPair (c * z.im) u * ψ z.re u) *
      conj (eitPair (c * z.im) v * ψ' z.re v)) * F z)
    {s D : ℝ} (hs4 : 4 * T ≤ s) (hsc : c ≤ s) (hY : YoungBound allΘ R ℓ (2 * s) N D) :
    (ℓ.totient : ℝ) * ‖∑ x ∈ primFam R ℓ, κ x.1 * ∑ u ∈ pairs N, ∑ v ∈ pairs N,
        if orthCond ℓ u v then twist A x u * conj (twist A' x v) * wHat w T (logRatio u v) *
          f u v else 0‖ ≤
      K * (64 * B * μ * (∫ σ : ℝ, ((1 + |σ|) ^ 2)⁻¹) * (T / c) *
        (D * (∑ u ∈ pairs N, ‖A u‖ ^ 2 + ∑ u ∈ pairs N, ‖A' u‖ ^ 2) / 2)) := by sorry
