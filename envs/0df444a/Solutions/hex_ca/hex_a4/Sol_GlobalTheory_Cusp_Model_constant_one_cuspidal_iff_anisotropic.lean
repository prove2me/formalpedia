-- Prove2me | solution 1 for GlobalTheory.Cusp.Model.constant_one_cuspidal_iff_anisotropic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T19:45:29.606825+00:00
-- url     : https://prove2.me/submissions/cf2f793e-6cd3-4c19-8c63-4d2111512dbd

import Mathlib
import Definitions.hex_32.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemL2OfBoundedContinuousInvariant
import Definitions.hex_aa.hex_cf.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ConstantOneNotCuspidalOfIsotropic
import Theorems.hex_d1.hex_41.Thm_GlobalTheory_Cusp_Model_constant_one_not_cuspidal_of_isotropic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Set GlobalTheory.AutomorphicL2Unitary
open scoped ENNReal Pointwise
open GlobalTheory GlobalTheory.Cusp GlobalTheory.Cusp.Model
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta GlobalTheory.Mem.Th CuspDecay.Model
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V : HSp D} (μ : Measure (GA D V)) [μ.IsHaarMeasure]
namespace GlobalTheory.Cusp.Model
theorem _root_.solution : constantOneDividedPowerChartLift V μ ∈ L2cusp V μ ↔ wittIndex V = 0 :=
  ⟨fun h => by_contra fun h0 => constant_one_not_cuspidal_of_isotropic μ (Nat.pos_of_ne_zero h0) h, fun h => toL2_mem_cuspidal _
    ⟨continuous_const, fun _ _ _ => rfl, fun r C hC => absurd hC (wittIndex_eq_zero_iff_isAniso.1 h r C)⟩⟩
end GlobalTheory.Cusp.Model
