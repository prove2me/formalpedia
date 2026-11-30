-- Prove2me | solution 1 for V7.Stage5AboveTwoLowerS5F.physicalForward_backward
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T20:53:49.380337+00:00
-- url     : https://prove2.me/submissions/89c8cd19-6e2a-4d45-a22e-cafd14c5fb59

import Definitions.hex_3b.hex_b3.Def_V7_Proofs_Stage5AboveTwoLowerS5F_CompletedTrace
import Definitions.hex_d7.hex_08.Def_V7_Proofs_Stage5AboveTwoLowerS5F_PhysicalScaling

set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5F
namespace V7.Stage5AboveTwoLowerS5F
theorem _root_.solution (x0 : Point d) {R rT : ℝ}
    (hR : 0 < R) (hrT : 0 < rT) (x : Point d) :
    physicalForward x0 R rT (physicalBackward x0 R rT x) = x := by
  unfold physicalForward physicalBackward
  have hscale : (R / rT) * (rT / R) = 1 := by field_simp
  rw [smul_smul, hscale, one_smul]
  module
end V7.Stage5AboveTwoLowerS5F
