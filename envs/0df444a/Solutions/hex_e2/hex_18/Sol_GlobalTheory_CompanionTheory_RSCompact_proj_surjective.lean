-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RSCompact.proj_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:05:33.637483+00:00
-- url     : https://prove2.me/submissions/728ddc6b-80e4-4bfb-aab9-957fd5666358

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_09.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinBasicThird
import Theorems.hex_07.hex_b4.Thm_GlobalTheory_CompanionTheory_RSCompact_exists_lift
import Theorems.hex_35.hex_8f.Thm_GroundTheory_Automorphic_Reduction_finAt_mul
import Theorems.hex_53.hex_e7.Thm_GroundTheory_Automorphic_Reduction_infAt_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory
open Ad3 Ad3.R
open GroundTheory.Automorphic
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact finAt_mul infAt_mul finAt_one infAt_one)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RSCompact
namespace GlobalTheory.CompanionTheory.RSCompact
theorem _root_.solution (hL : ∀ (v : Pl) (x : GL (Fin 2) (Qv v)), ∃ h, IsLoc2 v x h)
    (S : Finset Pl) : Function.Surjective (proj S) := by
  classical
  intro y
  obtain ⟨h, h1, h2, h3⟩ := exists_lift hL
    (fun v => if hv : v ∈ S then (y ⟨v, hv⟩).1 else 1) S
  have hK : h ∈ (maxCompact : Subgroup G2) := by
    refine ⟨fun w => ?_, fun v => ?_⟩
    · rw [h3]
      exact one_mem _
    · by_cases hv : v ∈ S
      · rw [h1 v hv, dif_pos hv]
        exact (y ⟨v, hv⟩).2
      · rw [h2 v hv]
        exact one_mem _
  refine ⟨⟨h, hK⟩, ?_⟩
  funext v
  refine Subtype.ext ?_
  change finAt v.1 h = (y v).1
  rw [h1 v.1 v.2, dif_pos v.2]
end GlobalTheory.CompanionTheory.RSCompact
