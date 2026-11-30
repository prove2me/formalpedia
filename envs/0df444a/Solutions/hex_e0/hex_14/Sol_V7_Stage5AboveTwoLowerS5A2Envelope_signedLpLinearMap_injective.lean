-- Prove2me | solution 1 for V7.Stage5AboveTwoLowerS5A2Envelope.signedLpLinearMap_injective
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:50:08.517551+00:00
-- url     : https://prove2.me/submissions/944ea29e-e431-43bc-97c7-e81a631d503b

import Definitions.hex_38.hex_92.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_SymmetryClassification
import Definitions.hex_9f.hex_32.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_SymmetryEquivariance
import Theorems.hex_42.hex_9c.Thm_O3_lpNorm_eq_zero_iff
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
attribute [local simp] O3.lpNorm_zero



set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5A2Envelope
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5ARepair
namespace V7.Stage5AboveTwoLowerS5A2Envelope
theorem _root_.solution {p : ℝ} (hp : 2 < p)
    {Q Qdual : Point d → Point d} (hsym : SignedLpSymmetry p Q Qdual) :
    Function.Injective (signedLpLinearMap Q Qdual hsym) := by
  intro x y hxy
  have hsub : Q (x - y) = 0 := by
    change (signedLpLinearMap Q Qdual hsym) (x - y) = 0
    rw [map_sub, hxy, sub_self]
  have hn := hsym.1 (x - y)
  change O3.lpNorm p (Q (x - y)) = O3.lpNorm p (x - y) at hn
  rw [hsub, O3.lpNorm_zero (by linarith : 0 < p)] at hn
  have hz : x - y = 0 := (O3.lpNorm_eq_zero_iff (by linarith : 0 < p)).mp hn.symm
  exact sub_eq_zero.mp hz
end V7.Stage5AboveTwoLowerS5A2Envelope
