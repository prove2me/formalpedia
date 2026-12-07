-- Prove2me | solution 1 for Ad3.S.PLB.mvt2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:02:11.801071+00:00
-- url     : https://prove2.me/submissions/8324266f-a26c-49b3-8a78-d4f61f1c2ba4

import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_be.hex_0c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_SecondDifferenceCpowBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperHalfPlane hiding I
open MeasureTheory Complex CongruenceSubgroup Filter Topology NumberField IsDedekindDomain
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementSection (localChar)
open scoped MatrixGroups ModularForm Modular ComplexConjugate Real ArithmeticFunction.Moebius NumberTheorySymbols
open Ad3 Ad3.S
open Ad3.S.PLB
namespace Ad3.S.PLB
theorem _root_.solution {h h' h'' : ℝ → ℂ} {K : ℝ}
    (d1 : ∀ t ∈ Set.Icc (0:ℝ) 1, HasDerivAt h (h' t) t)
    (d2 : ∀ t ∈ Set.Icc (0:ℝ) 1, HasDerivAt h' (h'' t) t)
    (h0 : h' 0 = 0) (hK : ∀ t ∈ Set.Icc (0:ℝ) 1, ‖h'' t‖ ≤ K) : ‖h 1 - h 0‖ ≤ K := by
  have hK0 : 0 ≤ K := le_trans (norm_nonneg _) (hK 0 ⟨le_rfl, zero_le_one⟩)
  have b1 : ∀ t ∈ Set.Icc (0:ℝ) 1, ‖h' t‖ ≤ K := by
    intro t ht
    have := norm_image_sub_le_of_norm_deriv_le_segment' (f := h') (f' := h'') (C := K)
      (fun x hx => (d2 x hx).hasDerivWithinAt) (fun x hx => hK x (Set.Ico_subset_Icc_self hx)) t ht
    rw [h0, sub_zero] at this
    nlinarith [ht.1, ht.2]
  exact norm_image_sub_le_of_norm_deriv_le_segment_01' (fun x hx => (d1 x hx).hasDerivWithinAt)
    (fun x hx => b1 x (Set.Ico_subset_Icc_self hx))
end Ad3.S.PLB
