-- Prove2me | solution 1 for GlobalTheory.AdelicLatMove.frame_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T15:44:22.139051+00:00
-- url     : https://prove2.me/submissions/bb3fdcdf-d36a-4066-aeeb-9bb9a16257e2

import Mathlib
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_48.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemLatOIffExistsActO
import Theorems.hex_58.hex_ea.Thm_GlobalTheory_AdelicLatMove_mt_mul
import Theorems.hex_87.hex_fb.Thm_GlobalTheory_AdelicLatMove_mt_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
noncomputable section
open GlobalTheory GlobalTheory.AdelicLatMove
variable {D : D7}
namespace GlobalTheory.AdelicLatMove
theorem _root_.solution (V : HSp D) (g : GA D V) (β β' : GL (Fin V.rank) (EAf D))
    (hg : β'.val = (mt V g).map (toEAf D) * β.val) : β.val = (mt V g⁻¹).map (toEAf D) * β'.val := by
  rw [hg, ← Matrix.mul_assoc, ← Matrix.map_mul, ← mt_mul, inv_mul_cancel, mt_one,
    Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul]
end GlobalTheory.AdelicLatMove
