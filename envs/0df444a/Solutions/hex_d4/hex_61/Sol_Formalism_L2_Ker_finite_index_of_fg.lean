-- Prove2me | solution 1 for Formalism.L2.Ker.finite_index_of_fg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T21:07:09.18305+00:00
-- url     : https://prove2.me/submissions/476cd721-c6e5-4cee-9031-2a385fde24f2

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
import Theorems.hex_b5.hex_17.Thm_Formalism_L2_Ker_half_periods_torsion
import Theorems.hex_00.hex_75.Thm_Formalism_L2_Ker_fg_of_le_fg
import Theorems.hex_2b.hex_a6.Thm_Formalism_L2_Ker_fg_of_nsmul
import Theorems.hex_b2.hex_56.Thm_Formalism_L2_Ker_relIdx_ne_zero_of_tor
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb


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
theorem _root_.solution : IdxOfFG := by
  intro E _ _ _ ι _ a b emb δ AA0 SS N N' c hc hfg
  obtain ⟨tA, tB, tL⟩ := half_periods_torsion E ι a b emb δ AA0 SS N N' c hc
  exact ⟨relIdx_ne_zero_of_tor _ _ c hc tA (fg_of_nsmul hfg c hc tA),
    relIdx_ne_zero_of_tor _ _ c hc (fun x hx => tL x hx.1) (fg_of_le_fg hfg inf_le_left),
    relIdx_ne_zero_of_tor _ _ c hc tB (fg_of_nsmul hfg c hc tB)⟩
end Formalism.L2.Ker
