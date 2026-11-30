-- Prove2me | solution 1 for BKAR.Forest.ActiveExtension.singletonGrowth_branchIntegralAux_eq_integral_partialDeriv_interpWithFill_of_activeEdges_eq_empty
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T08:43:10.062881+00:00
-- url     : https://prove2.me/submissions/a5e75f4f-6b51-4959-8e20-616fea338573

import Definitions.hex_ea.hex_dd.Def_BKAR_OrderedBranch
import Definitions.hex_fb.hex_c6.Def_BKAR_OrderedTerminal
import Theorems.hex_c3.hex_ee.Thm_BKAR_Forest_OrderedGrowth_branchIntegralAux_cons_nil_eq_integral_partialDeriv_standardInterp
import Theorems.hex_45.hex_fe.Thm_BKAR_Forest_interpWithFill_eq_standardInterp_of_activeEdges_eq_empty


set_option autoImplicit false
noncomputable section
open BKAR
open BKAR.Forest
variable {V : Type*} [Fintype V] [DecidableEq V]
open BKAR.Forest.ActiveExtension
variable {F : Forest V} {e : Edge V}
namespace BKAR.Forest.ActiveExtension
theorem _root_.solution
    (h : ActiveExtension F e) (top : ℝ) (u : F.EdgeParam → ℝ)
    (ρ : (Edge V → ℝ) → ℝ) (hterm : h.forest.activeEdges = ∅) :
    h.singletonGrowth.branchIntegralAux top u ρ =
      ∫ t in 0..top, partialDeriv e ρ
        (h.forest.interpWithFill (h.extension.extendParam u t) t) := by
  rw [singletonGrowth, OrderedGrowth.branchIntegralAux_cons_nil_eq_integral_partialDeriv_standardInterp]
  apply intervalIntegral.integral_congr
  intro t _
  change partialDeriv e ρ
      (h.forest.standardInterp (h.extension.extendParam u t)) =
    partialDeriv e ρ
      (h.forest.interpWithFill (h.extension.extendParam u t) t)
  rw [← h.forest.interpWithFill_eq_standardInterp_of_activeEdges_eq_empty
    (h.extension.extendParam u t) t hterm]
end BKAR.Forest.ActiveExtension
