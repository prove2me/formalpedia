-- Prove2me | solution 1 for GlobalTheory.riemannTheta_eq_theta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-24T23:31:52.366023+00:00
-- url     : https://prove2.me/submissions/424ca1ec-2b71-4601-82e2-c7f1df0fd32d

import Mathlib
import Definitions.hex_e6.hex_e9.Def_ReciprocityTheory_ThetaQuasiPeriods_PeriodLattice
import Definitions.hex_69.hex_88.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsEventuallyNormRiemannThetaTermLe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex Matrix Filter Topology MeasureTheory
open scoped Real
noncomputable section
open GlobalTheory
variable {ι κ : Type*}
variable [Fintype ι] [Fintype κ]
namespace GlobalTheory
theorem _root_.solution (a b : ι → ℝ) (Ω : Matrix ι ι ℂ) (v : ι → ℂ) :
    riemannTheta a b Ω v = ReciprocityTheory.PTheta.theta a b v Ω := rfl
end GlobalTheory
