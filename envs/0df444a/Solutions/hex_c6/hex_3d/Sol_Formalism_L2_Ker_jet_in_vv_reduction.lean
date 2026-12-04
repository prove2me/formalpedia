-- Prove2me | solution 1 for Formalism.L2.Ker.jet_in_vv_reduction
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T22:39:23.531465+00:00
-- url     : https://prove2.me/submissions/6071c2b4-d33f-4963-8a66-b3f643804b40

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
import Theorems.hex_c2.hex_a9.Thm_Formalism_L2_Ker_jet_weight
import Theorems.hex_3a.hex_2d.Thm_Formalism_L2_Ker_jetMap_shift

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
namespace Formalism.L2.Ker
theorem _root_.solution : JetInVVRed := by
  intro h1 h2 K _ _ ι _ a b hab lam lam' n hw J P hP
  rw [jetMap_shift]
  apply h2 K ι b lam'
  have e : (fun τ r => (lam' τ).natW r) = extNu b (fun τ r => (lam τ).natW r + n τ) := by
    funext τ r; exact hw τ r
  rw [e]
  exact jet_weight K ι a b hab J _ _ (h1 K ι a lam n P hP)
end Formalism.L2.Ker
