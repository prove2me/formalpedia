-- Prove2me | solution 1 for ThreeSum.TernaryExtensionEncoding.trajectory_constantCoefficient
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T10:29:55.707481+00:00
-- url     : https://prove2.me/submissions/35a307a9-bd8b-4fe1-911d-4279c28cf0ad

import Definitions.hex_26.hex_fb.Def_Submission_ThreeSum_TernaryExtensionSearchCorrect
import Definitions.hex_1b.hex_f0.Def_Submission_ThreeSum_TernaryOriginalRowMenu
import Definitions.hex_1b.hex_07.Def_Submission_ThreeSum_LightExtensionSeedRow
import Definitions.hex_54.hex_3a.Def_Submission_ThreeSum_LightNaturalDot
import Definitions.hex_79.hex_70.Def_Submission_ThreeSum_TernaryExtensionSeedSemantics
import Theorems.hex_45.hex_d1.Thm_ThreeSum_TernaryExtensionEncoding_trajectory_encode
import Theorems.hex_6d.hex_25.Thm_ThreeSum_TernaryExtensionEncoding_encode_mod


set_option autoImplicit false
noncomputable section
open ThreeSum ThreeSum.TernaryExtensionEncoding
open Polynomial Finset
open scoped BigOperators
variable {p : ℕ} [Fact p.Prime]
set_option maxHeartbeats 3000000
attribute [local instance] ThreeSum.TernaryExtensionEncoding._p2m_local_instance_7138b7e7ca_12
variable {f : (ZMod p)[X]}
namespace ThreeSum.TernaryExtensionEncoding
theorem _root_.solution (hf : f.Monic) (hd : 0<f.natDegree)
    (x y : AdjoinRoot f) (i : ℕ) :
    (LightExtensionSeedRow.trajectory (encodedMul hf) (encode hf x) (encode hf y) i)%p=
      (constantCoefficient hf hd (y*x^i)).val := by
  rw [trajectory_encode,encode_mod]
end ThreeSum.TernaryExtensionEncoding
