-- Prove2me | Theorems.hex_3e.hex_12.Thm_GlobalTheory_InterpLimit_tendstoUniformlyOn_iteratedFDeriv_interp
-- name    : GlobalTheory.InterpLimit.tendstoUniformlyOn_iteratedFDeriv_interp
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T10:43:37.959507+00:00
-- url     : https://prove2.me/theorems/3e125e68-063d-560d-9514-df1638c7eedb
-- title:
--   Interp Limit: tendsto Uniformly On iterated FDeriv interp
-- statement:
--   The Interp Limit construction uses the tendsto Uniformly On iterated FDeriv interp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CutoffInterpolationUniformLimit.lean#L66-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CutoffInterpolationUniformLimit.lean#L66-L154

import Mathlib
import Definitions.hex_55.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightBoundConst
import Definitions.hex_1f.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IteratedFderivParametricUniformBoundStatement
import Definitions.hex_e4.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CutoffInterpolationUniformLimit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology Set GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HermitianInterpolation GlobalTheory.InterpCurv
open scoped ComplexOrder ContDiff
noncomputable section
open GlobalTheory GlobalTheory.InterpLimit

theorem GlobalTheory.InterpLimit.tendstoUniformlyOn_iteratedFDeriv_interp {ι n : Type} [Fintype ι] [Fintype n]
    [DecidableEq n] {Cμ κ : ℝ} {χ : ℝ → ℝ} (hχ : IsCutoff χ) (hκ : 2 * Cμ + 2 < κ)
    {U : Set (ι → ℂ)} {H₀ H : (ι → ℂ) → Matrix n n ℂ} {r : (ι → ℂ) → ℝ}
    (h₀ : IsPosFrame U H₀) (h₁ : IsPosFrame U H) (hr : ContDiffOn ℝ ∞ r U)
    (hre : ∀ z ∈ U, Real.exp 1 ≤ r z) (hc : PowComparable U r Cμ H₀ H)
    (K : Set (ι → ℂ)) (hK : IsCompact K) (hKU : K ⊆ U) (k : ℕ) (a b : n) :
    TendstoUniformlyOn
      (fun (R : ℝ) z => iteratedFDeriv ℝ k (fun x => interp H₀ H (cutWeight χ κ R r) x a b) z)
      (iteratedFDeriv ℝ k fun x => H x a b) atTop K := by sorry
