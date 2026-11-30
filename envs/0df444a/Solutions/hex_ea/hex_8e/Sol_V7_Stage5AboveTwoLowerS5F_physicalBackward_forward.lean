-- Prove2me | solution 1 for V7.Stage5AboveTwoLowerS5F.physicalBackward_forward
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T19:56:06.602+00:00
-- url     : https://prove2.me/submissions/e92c1518-ec4e-4666-be08-f305fd2d8863

import Definitions.hex_3b.hex_b3.Def_V7_Proofs_Stage5AboveTwoLowerS5F_CompletedTrace
import Definitions.hex_d7.hex_08.Def_V7_Proofs_Stage5AboveTwoLowerS5F_PhysicalScaling

set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5F
namespace V7.Stage5AboveTwoLowerS5F
theorem _root_.solution (x0 : Point d) {R rT : ℝ}
    (hR : 0 < R) (hrT : 0 < rT) (z : Point d) :
    physicalBackward x0 R rT (physicalForward x0 R rT z) = z := by
  unfold physicalForward physicalBackward
  have hscale : (rT / R) * (R / rT) = 1 := by field_simp
  rw [show x0 + (R / rT) • z - x0 = (R / rT) • z by module,
    smul_smul, hscale, one_smul]
end V7.Stage5AboveTwoLowerS5F
