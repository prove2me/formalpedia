-- Prove2me | solution 2 for GlobalTheory.TwistSwap.swapE_mem_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-07T20:47:14.311497+00:00
-- url     : https://prove2.me/submissions/d0529b2f-f002-4dd9-ab42-68b8eb9777e1

import Mathlib
import Definitions.hex_02.hex_89.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CompatibleThetaRestrictions
import Definitions.hex_58.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointIsotropicDecomposition
import Definitions.hex_f0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CartFrSgn
import Definitions.hex_d4.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_CovolOneIntegralAdd
import Definitions.hex_5a.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilConstantTermSourceTargetConjAdjointCorr
import Theorems.hex_58.hex_bf.Thm_GlobalTheory_TwistSwap_swapE_symm_apply
import Theorems.hex_69.hex_50.Thm_GlobalTheory_MixModel_ratMx_adj
import Theorems.hex_fe.hex_58.Thm_GlobalTheory_MixModel_ratMx_mul
import Theorems.hex_43.hex_b5.Thm_GlobalTheory_MixModel_rat_mem
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum MeasureTheory NumberField Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.TwistSwap
open GlobalTheory.MixModel
variable {D : D7}
namespace GlobalTheory.TwistSwap
theorem _root_.solution (S : HSp D) (t : ℕ) (y : Mx D S.rank t) :
    swapE S t y ∈ ratMx D t S.rank ↔ y ∈ ratMx D S.rank t := by
  constructor
  · intro hy
    have e : y = (swapE S t).symm (swapE S t y) := ((swapE S t).symm_apply_apply y).symm
    rw [e, swapE_symm_apply]
    exact ratMx_mul (rat_mem _) (ratMx_adj hy)
  · intro hy
    exact ratMx_mul (ratMx_adj hy) (rat_mem _)
end GlobalTheory.TwistSwap
