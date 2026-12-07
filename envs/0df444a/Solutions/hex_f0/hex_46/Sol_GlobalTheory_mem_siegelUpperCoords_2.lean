-- Prove2me | solution 2 for GlobalTheory.mem_siegelUpperCoords
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:04:09.29971+00:00
-- url     : https://prove2.me/submissions/fdec1ae3-ceca-45fb-bf27-ede1c43f3732

import Mathlib
import Definitions.hex_69.hex_88.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsEventuallyNormRiemannThetaTermLe
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_a1.hex_74.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_LineDerivListEqIteratedFDeriv
import Definitions.hex_ea.hex_af.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_HasSumLocallyUniformlyOnIteratedFDerivRiemannThe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex Matrix Filter Topology
open scoped Real
noncomputable section
open GlobalTheory
variable {ι : Type*} [Fintype ι]
variable {ι : Type*} [LinearOrder ι]
theorem solution {x : {p : ι × ι // p.1 ≤ p.2} → ℂ} :
    x ∈ siegelUpperCoords ι ↔ IsSiegel (symmOfUpper x) := by 
  exact Iff.rfl
