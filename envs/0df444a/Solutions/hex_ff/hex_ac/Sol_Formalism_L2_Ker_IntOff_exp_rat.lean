-- Prove2me | solution 1 for Formalism.L2.Ker.IntOff.exp_rat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T13:40:19.120035+00:00
-- url     : https://prove2.me/submissions/1c6a9f3d-608f-47f1-a32e-0a31ec3dbed8

import Definitions.hex_f5.hex_3b.Def_Formalism_LocalToGlobal_KernelLattices_FirstKernelLawReading
import Definitions.hex_75.hex_7d.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_IsAdmissibleFlagPairOfUnitriangularLeftAutomorph
import Definitions.hex_97.hex_70.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_AlternatingFormStandardHermitian
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_81.hex_ec.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_LinkThetaStatementFamily
import Definitions.hex_ee.hex_32.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_DualWeylPoint
import Definitions.hex_79.hex_7f.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_TensorBasis
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_d5.hex_7f.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PeriodLatticeFinitelyGenerated
import Theorems.hex_c8.hex_b5.Thm_Formalism_L2_Ker_IntOff_of_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Th1.H
variable {S : Finset ℕ}
namespace Formalism.L2.Ker
namespace IntOff
theorem _root_.solution {r : ℝ} {n : ℕ} (hn : 0 < n) {m : ℤ} (h : (n : ℝ) * r = (m : ℝ)) (k : ℤ) :
    IntOff S (Complex.exp ((k : ℂ) * ((Real.pi : ℂ) * Complex.I * (r : ℂ)))) := by
  refine IntOff.of_pow (n := 2 * n) (by omega) ?_
  rw [← Complex.exp_nat_mul]
  have h' : ((n : ℂ)) * (r : ℂ) = (m : ℂ) := by exact_mod_cast h
  have : ((2 * n : ℕ) : ℂ) * ((k : ℂ) * ((Real.pi : ℂ) * Complex.I * (r : ℂ))) = ((k * m : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast
    linear_combination (2 * (k : ℂ) * (Real.pi : ℂ) * Complex.I) * h'
  rw [this]
  exact Complex.exp_int_mul_two_pi_mul_I _
end IntOff
end Formalism.L2.Ker
