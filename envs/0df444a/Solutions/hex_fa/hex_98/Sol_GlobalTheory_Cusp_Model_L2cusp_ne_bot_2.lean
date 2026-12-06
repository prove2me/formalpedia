-- Prove2me | solution 2 for GlobalTheory.Cusp.Model.L2cusp_ne_bot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-05T20:48:19.448844+00:00
-- url     : https://prove2.me/submissions/5a3c047f-6cc8-4b1d-af7b-f2cb63f4e12a

import Mathlib
import Definitions.hex_32.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemL2OfBoundedContinuousInvariant
import Definitions.hex_aa.hex_cf.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ConstantOneNotCuspidalOfIsotropic
import Theorems.hex_6a.hex_6e.Thm_GlobalTheory_Cusp_Model_constant_one_L2_ne_zero
import Theorems.hex_ca.hex_a4.Thm_GlobalTheory_Cusp_Model_constant_one_cuspidal_iff_anisotropic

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
theorem _root_.solution (h : wittIndex V = 0) : L2cusp V μ ≠ ⊥ := fun e =>
  constant_one_L2_ne_zero μ ((Submodule.mem_bot ℂ).1 (e ▸ (constant_one_cuspidal_iff_anisotropic μ).2 h))
end GlobalTheory.Cusp.Model
