-- Prove2me | solution 1 for Formalism.L2.Ker.I3.JetMomEq.moments_of_jetMoments
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T15:47:22.743169+00:00
-- url     : https://prove2.me/submissions/fb7f031c-2141-4a08-bf8e-8d0d98b6e8ae

import Mathlib
import Definitions.hex_4d.hex_96.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_JetMomTA
import Definitions.hex_83.hex_14.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_JetMomEquiv
import Theorems.hex_98.hex_c0.Thm_Formalism_L2_Ker_I3_JetMomEq_packetMoment_of_splitMoments
import Theorems.hex_25.hex_b2.Thm_Formalism_L2_Ker_I3_JetMomEq_momentLawUnderBasisChange_iff_largerSupportMomentCondition

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker Formalism.L2.Ker.I3 Formalism.L2.Ker.I3.JetMomEq
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker Formalism.L2.Ker.I3.JetMomA
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} (B : Base D cc δ) (χ : IdE D → ℂ)
namespace Formalism.L2.Ker.I3.JetMomEq
theorem _root_.solution (h : JetMomT) (hc : IsCurveIdeal D cc) (hd : IsDiscriminantTwelfthRootOfIdealLattice D cc δ) (hχ : IsChi D χ) :
    B.MomP χ := by
  exact ⟨packetMoment_of_splitMoments B χ (fun q _ hs hcop lam => (h D cc δ B hc hd χ hχ q hs hcop lam).2.1),
    (momentLawUnderBasisChange_iff_largerSupportMomentCondition B χ).mp (fun q _ hs hcop lam => (h D cc δ B hc hd χ hχ q hs hcop lam).2.2)⟩
end Formalism.L2.Ker.I3.JetMomEq
