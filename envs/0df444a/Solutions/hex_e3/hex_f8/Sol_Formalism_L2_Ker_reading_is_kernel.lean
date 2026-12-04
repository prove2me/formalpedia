-- Prove2me | solution 1 for Formalism.L2.Ker.reading_is_kernel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T00:02:20.011704+00:00
-- url     : https://prove2.me/submissions/c46ea2a8-7e28-47b2-b6c6-a23a84b235e9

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
import Theorems.hex_4f.hex_de.Thm_Formalism_L2_Ker_kernel_comparison_holds
import Theorems.hex_53.hex_7a.Thm_Formalism_L2_Ker_theta_coset_kernel
import Theorems.hex_c6.hex_fc.Thm_Formalism_L2_Ker_push_opU
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he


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
open Formalism.L2.Col
variable {D : D7} {X : Fields} (s : Seam D X) {a b : ℕ}
namespace Formalism.L2.Ker
theorem _root_.solution : ReadIsKer := by
  intro D X u C r s A T e S0 i hyp c c'
  obtain ⟨hsc, hlev, h⟩ := hyp
  obtain ⟨he, hlat, hint, i1, i2, i3, hX⟩ := h c c'
  obtain ⟨n, ρ, t, hρ, ht, hΘ⟩ := theta_coset_kernel _ _ _ _ (X.embC A.σ₀) A.δ A.d A.sc A.AA r.SS (r.N i c) (r.N (i + 1) c') r.lev S0
    (r.Xi i c c') (A.e _ _ (r.N i c) (r.N (i + 1) c')) hint i1 i2 i3 hlev hX
  refine (kernel_comparison_holds D T e S0 _ _ _ _ _).1 ⟨n, ρ, fun k => s.pt (t k), hρ, fun k => ?_, ?_⟩
  · obtain ⟨a, ha, h2⟩ := ht k
    exact ⟨a, ha, hlat _ h2⟩
  · funext z
    unfold KerRead.Th Seam.push
    rw [hΘ]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hsc, push_opU, he]
end Formalism.L2.Ker
