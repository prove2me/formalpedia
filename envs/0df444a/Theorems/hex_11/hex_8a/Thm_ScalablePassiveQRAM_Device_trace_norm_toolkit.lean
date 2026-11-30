-- Prove2me | Theorems.hex_11.hex_8a.Thm_ScalablePassiveQRAM_Device_trace_norm_toolkit
-- name    : ScalablePassiveQRAM.Device.trace_norm_toolkit
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T23:54:05.120832+00:00
-- url     : https://prove2.me/theorems/118a33fd-ff83-58c6-9275-3b5988e7d404
-- title:
--   Trace-norm toolkit (triangle, channels, partial trace, pure states, gentle measurement)
-- statement:
--   Standard properties of the (unhalved) trace norm $\|M\|_1=\operatorname{tr}\sqrt{M^\dagger M}$ on finite-dimensional matrices:
--
--   1. triangle inequality $\|M+N\|_1\le\|M\|_1+\|N\|_1$, homogeneity $\|cM\|_1=|c|\,\|M\|_1$ and nonnegativity;
--   2. $\|\rho\|_1=1$ for every density operator $\rho$;
--   3. contractivity under every quantum channel $\mathcal N$ in Kraus form, $\|\mathcal N(M)\|_1\le\|M\|_1$, also for $\mathrm{id}_R\otimes\mathcal N$, which moreover maps density operators to density operators;
--   4. contractivity under partial traces;
--   5. for vectors $\psi,\varphi$: $\big\||\psi\rangle\langle\psi|-|\varphi\rangle\langle\varphi|\big\|_1\le(\|\psi\|+\|\varphi\|)\|\psi-\varphi\|$;
--   6. gentle measurement for a projection $P$: $\|\rho-P\rho P\|_1\le 2\sqrt{1-\operatorname{tr}(P\rho)}$ (Winter; used in (70)).
--
--   These facts are used in the proofs of Theorem 8 and Corollary 10.
-- source:
--   Jain, Dalzell, Hann, Scalable Passive QRAM, STOC 2027 submission #129, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/129.pdf, proofs of Theorem 8 (70) and Corollary 10, pp.29-31

import Definitions.hex_20.hex_d7.Def_ScalablePassiveQRAM_Device_Energy
import Mathlib

open scoped BigOperators Matrix
set_option synthInstance.maxSize 10000
noncomputable section
namespace ScalablePassiveQRAM.Device
local instance trace_norm_toolkitDecidable (p : Prop) : Decidable p := Classical.propDecidable p
local instance trace_norm_toolkitDecidableEq (a : Type) : DecidableEq a := Classical.decEq a

/-- Standard trace-norm facts used by the noise bounds (unhalved Schatten 1-norm). -/
theorem trace_norm_toolkit :
    (∀ {a : Type} [Fintype a] [DecidableEq a] (M N : Op a),
      WildeQIT.traceNorm (M + N) ≤ WildeQIT.traceNorm M + WildeQIT.traceNorm N) ∧
    (∀ {a : Type} [Fintype a] [DecidableEq a] (c : ℂ) (M : Op a),
      WildeQIT.traceNorm (c • M) = ‖c‖ * WildeQIT.traceNorm M) ∧
    (∀ {a : Type} [Fintype a] [DecidableEq a] (M : Op a), 0 ≤ WildeQIT.traceNorm M) ∧
    (∀ {a : Type} [Fintype a] [DecidableEq a] (ρ : Op a), WildeQIT.IsDensityOperator ρ →
      WildeQIT.traceNorm ρ = 1) ∧
    (∀ {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
      (N : WildeQIT.QChannel a b) (M : Op a), WildeQIT.traceNorm (N.apply M) ≤ WildeQIT.traceNorm M) ∧
    (∀ {a b r : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype r] [DecidableEq r]
      (N : WildeQIT.QChannel a b) (M : Op (r × a)),
      WildeQIT.traceNorm (extend N.apply M) ≤ WildeQIT.traceNorm M ∧
      (WildeQIT.IsDensityOperator M → WildeQIT.IsDensityOperator (extend N.apply M))) ∧
    (∀ {a r : Type} [Fintype a] [DecidableEq a] [Fintype r] [DecidableEq r] (M : Op (a × r)),
      WildeQIT.traceNorm (WildeQIT.partialTraceRight M) ≤ WildeQIT.traceNorm M ∧
      WildeQIT.traceNorm (WildeQIT.partialTraceLeft M) ≤ WildeQIT.traceNorm M) ∧
    (∀ {a : Type} [Fintype a] [DecidableEq a] (ψ φ : a → ℂ),
      WildeQIT.traceNorm (Matrix.vecMulVec ψ (star ψ) - Matrix.vecMulVec φ (star φ)) ≤
        (Real.sqrt (∑ i, ‖ψ i‖^2) + Real.sqrt (∑ i, ‖φ i‖^2)) * Real.sqrt (∑ i, ‖ψ i - φ i‖^2)) ∧
    (∀ {a : Type} [Fintype a] [DecidableEq a] (ρ P : Op a), WildeQIT.IsDensityOperator ρ →
      P.conjTranspose = P → P * P = P →
      WildeQIT.traceNorm (ρ - P * ρ * P) ≤ 2 * Real.sqrt (1 - (P * ρ).trace.re)) := by sorry

end ScalablePassiveQRAM.Device
