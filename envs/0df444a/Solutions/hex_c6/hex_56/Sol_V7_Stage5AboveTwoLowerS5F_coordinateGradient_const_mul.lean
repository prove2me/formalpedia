-- Prove2me | solution 1 for V7.Stage5AboveTwoLowerS5F.coordinateGradient_const_mul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T20:41:12.425253+00:00
-- url     : https://prove2.me/submissions/4b070d6a-f5cf-434f-9973-e4ac6f7cdf2a

import Definitions.hex_e6.hex_fd.Def_V7_Proofs_Stage5AboveTwoLowerS5F_CompletionData
import Definitions.hex_c8.hex_d8.Def_V7_Proofs_Stage5AboveTwoLowerS5F_ObjectiveData
import Theorems.hex_b9.hex_6c.Thm_O3_Stage2RouteD_pairing_smul_left


set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5F
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5ARepair
open Stage5AboveTwoLowerS5A2Envelope
namespace V7.Stage5AboveTwoLowerS5F
theorem _root_.solution (f : Point d → ℝ) (g : Point d → Point d)
    (c : ℝ) (hgrad : O3.IsCoordinateGradient f g) :
    O3.IsCoordinateGradient (fun x => c * f x) (fun x => c • g x) := by
  intro x
  obtain ⟨hdiff, hderiv⟩ := hgrad x
  refine ⟨hdiff.const_mul c, ?_⟩
  intro h
  rw [fderiv_const_mul hdiff]
  change c * fderiv ℝ f x h = pairing (c • g x) h
  rw [hderiv]
  exact (O3.Stage2RouteD.pairing_smul_left c (g x) h).symm
end V7.Stage5AboveTwoLowerS5F
