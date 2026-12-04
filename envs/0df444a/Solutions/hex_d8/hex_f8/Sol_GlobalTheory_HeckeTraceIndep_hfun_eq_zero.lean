-- Prove2me | solution 1 for GlobalTheory.HeckeTraceIndep.hfun_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T20:18:30.705117+00:00
-- url     : https://prove2.me/submissions/443320e0-e58c-4891-921f-08b9a4ac4b59

import Mathlib
import Definitions.hex_c2.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GaloisRepOfPolarizedCuspidal
import Definitions.hex_72.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LinearIndependentTrace
import Definitions.hex_78.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasCompactSupportHfun

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.BCT
open scoped Classical TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.HeckeTraceIndep
variable {G : Type} [Group G]
variable (K' U : Subgroup G) [Fintype (K' ⧸ U.subgroupOf K')] (s : Finset G) (a : G → ℂ)
namespace GlobalTheory.HeckeTraceIndep
theorem _root_.solution (y : G) (hy : ∀ q : K' ⧸ U.subgroupOf K', ∀ g ∈ s, (((q.out : K') : G) * g)⁻¹ * y ∉ K') :
    hfun K' U s a y = 0 := by
  unfold hfun
  refine Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun g hg => ?_
  rw [if_neg (fun h => hy q g hg (QuotientGroup.eq.1 h)), mul_zero]
end GlobalTheory.HeckeTraceIndep
