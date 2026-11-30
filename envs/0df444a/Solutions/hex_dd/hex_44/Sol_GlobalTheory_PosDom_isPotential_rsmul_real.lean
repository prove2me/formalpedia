-- Prove2me | solution 1 for GlobalTheory.PosDom.isPotential_rsmul_real
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T10:25:28.508381+00:00
-- url     : https://prove2.me/submissions/9f58021d-209f-4b94-8856-3c9e5b14bacd

import Mathlib
import Definitions.hex_be.hex_1c.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IsPotentialOfFun
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_ce.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PositivePotentialMinusSmallMultiplePsh
import Definitions.hex_a9.hex_09.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_BoundaryPolynomialFunctions
import Definitions.hex_d8.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialsBoundedByPositive

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.PosDom
open Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M FinHolAtlas
open scoped ContDiff
variable {e : ℕ} {X : Type} [TopologicalSpace X]
namespace GlobalTheory.PosDom
theorem _root_.solution {A : FinHolAtlas e X} {P : LocPot X} (hP : IsPotential A P) (c : ℝ) :
    IsPotential A (P.rsmul c) := by
  refine ⟨fun x j => contDiffOn_const.mul (hP.1 x j), fun x x' y hy => ?_⟩
  obtain ⟨W, hW, hyW, G, hG, hGeq⟩ := hP.2 x x' y hy
  refine ⟨W, hW, hyW, fun z => (c : ℂ) * G z, fun j => analyticOnNhd_const.mul (hG j), fun z hz => ?_⟩
  have := hGeq z hz
  simp only [LocPot.rsmul, Complex.re_ofReal_mul]
  rw [← this]; ring
end GlobalTheory.PosDom
