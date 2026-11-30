-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Small.selfInt_shiftH
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:58:02.984453+00:00
-- url     : https://prove2.me/submissions/794966eb-eae7-4ed0-8605-d57eb3b139c4

import Mathlib
import Definitions.hex_6f.hex_bb.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_HasMultiplier
import Definitions.hex_75.hex_e0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PTopConstantTwist
import Definitions.hex_81.hex_83.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ShiftHEqTensorConstLine
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_CompanionTheory_Ar_Small_shiftH_eq_tensor_constLine
import Theorems.hex_e2.hex_e7.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_TopConstantTwist_proof_a1c9cf0d204c
import Theorems.hex_ac.hex_49.Thm_P2M_GroundTheory_Heights__Heights_Telescope_proof_1fa19b0518b8


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar.Small Filter Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Small
namespace GlobalTheory.CompanionTheory.Ar.Small
theorem _root_.solution : ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (P : Ideal (MRing ι)) (D : ℕ)
    (A : HermLine ι) (t : ℝ) (II : IntersectionSystem), IsIntersectionSystem II → IsArithVar P (D + 1) →
    IsSmoothHerm A →
    II K ι P (D + 1) (fun _ => shiftH A t) =
      II K ι P (D + 1) (fun _ => A) + ((D : ℝ) + 1) * t * geomDeg P A D := by
  intro K _ ι _ P D A t II hII hP hA
  have h := GroundTheory.Heights₂.Heights.HilbertSamuel.TopConstantTwist.proof K ι P D A (-t) II hII hP hA
  rw [shiftH_eq_tensor_constLine, h]
  push_cast
  ring
end GlobalTheory.CompanionTheory.Ar.Small
