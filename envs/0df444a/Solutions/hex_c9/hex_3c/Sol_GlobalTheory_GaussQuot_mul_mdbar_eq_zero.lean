-- Prove2me | solution 1 for GlobalTheory.GaussQuot.mul_mdbar_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T04:58:26.974693+00:00
-- url     : https://prove2.me/submissions/f9817993-b904-46e0-95f2-fa611701217a

import Mathlib
import Definitions.hex_2b.hex_b4.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HermitianCurvatureForms
import Definitions.hex_80.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CovariantSecondFundamentalForm
import Definitions.hex_35.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiagValExtTraceNonneg
import Definitions.hex_50.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuotientBundleCurvatureFormula
import Theorems.hex_7e.hex_fa.Thm_GlobalTheory_HermFrame_mdbar_mul
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex ComplexConjugate Filter Topology
open scoped ComplexOrder ContDiff
open GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HermitianCurvatureForms
noncomputable section
open GlobalTheory GlobalTheory.GaussQuot
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
  [IsScalarTower ℝ ℂ V] {m l : Type} [Fintype m] [Fintype l] [DecidableEq m] [DecidableEq l]
namespace GlobalTheory.GaussQuot
theorem _root_.solution {p : Type} [Fintype p] {P : Matrix l p ℂ} {L : V → Matrix p l ℂ} {x : V}
    (hL : MContDiffAt 1 L x) (h1 : ∀ y, P * L y = 1) (η : V) : P * mdbar L x η = 0 := by
  have h := mdbar_mul (mContDiffAt_const P) hL η (z := x)
  rw [show (fun y => P * L y) = fun _ => (1 : Matrix l l ℂ) from funext h1, mdbar_const,
    mdbar_const, Matrix.zero_mul, add_zero] at h
  exact h.symm
end GlobalTheory.GaussQuot
