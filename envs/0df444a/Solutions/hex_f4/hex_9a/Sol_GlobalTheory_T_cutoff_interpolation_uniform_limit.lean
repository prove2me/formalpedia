-- Prove2me | solution 1 for GlobalTheory.T.cutoff_interpolation_uniform_limit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T13:42:12.40078+00:00
-- url     : https://prove2.me/submissions/2189376d-f0f8-40d8-8343-99e9b6fc93ca

import Mathlib
import Definitions.hex_e4.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CutoffInterpolationUniformLimit
import Definitions.hex_55.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightBoundConst
import Definitions.hex_e4.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CutoffInterpolationUniformLimitStatement
import Theorems.hex_3e.hex_12.Thm_GlobalTheory_InterpLimit_tendstoUniformlyOn_iteratedFDeriv_interp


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
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {ι n : Type} [Fintype ι] [Fintype n] [DecidableEq n] {Cμ κ : ℝ} {χ : ℝ → ℝ}, IsCutoff χ → 2 * Cμ + 2 < κ → ∀ {U : Set (ι → ℂ)} {H₀ H : (ι → ℂ) → Matrix n n ℂ} {r : (ι → ℂ) → ℝ}, IsPosFrame U H₀ → IsPosFrame U H → ContDiffOn ℝ ∞ r U → (∀ z ∈ U, Real.exp 1 ≤ r z) → PowComparable U r Cμ H₀ H → ∀ K : Set (ι → ℂ), IsCompact K → K ⊆ U → ∀ (k : ℕ) (a b : n), TendstoUniformlyOn (fun (R : ℝ) z => iteratedFDeriv ℝ k (fun x => interp H₀ H (cutWeight χ κ R r) x a b) z) (iteratedFDeriv ℝ k fun x => H x a b) atTop K := by
  first | exact @GlobalTheory.InterpLimit.tendstoUniformlyOn_iteratedFDeriv_interp | exact GlobalTheory.InterpLimit.tendstoUniformlyOn_iteratedFDeriv_interp | (intros; apply GlobalTheory.InterpLimit.tendstoUniformlyOn_iteratedFDeriv_interp <;> assumption)
end _root_.GlobalTheory.T
