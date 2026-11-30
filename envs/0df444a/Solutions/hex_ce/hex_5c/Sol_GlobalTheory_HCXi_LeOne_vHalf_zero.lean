-- Prove2me | solution 1 for GlobalTheory.HCXi.LeOne.vHalf_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T07:39:32.506538+00:00
-- url     : https://prove2.me/submissions/e9417d7d-7c46-45a6-94ca-75057991eb6c

import Mathlib
import Definitions.hex_16.hex_77.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsKMeas
import Definitions.hex_38.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_FrameIsotropicOrthonormal
import Definitions.hex_fe.hex_33.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_GramPositiveVolumeContinuous
import Definitions.hex_e1.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_MaximalCompactSubgroupProperties
import Definitions.hex_21.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_BlockEmbConjTranspose
import Definitions.hex_2c.hex_22.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsCompactHaarMeasure
import Definitions.hex_83.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_KsetTransitiveOfGram
import Definitions.hex_f0.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_HalfVolumeLeviRecursionStatement
import Definitions.hex_fa.hex_34.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_SphericalFunctionLeOne
import Theorems.hex_81.hex_3e.Thm_GlobalTheory_HCXi_LeOne_diag_re

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2 GlobalTheory.HCXi
open scoped ENNReal ComplexOrder
open GlobalTheory GlobalTheory.HCXi GlobalTheory.HCXi.LeOne
namespace GlobalTheory.HCXi.LeOne
theorem _root_.solution (k : ℕ) (x : Mat k 0) :
    vHalf k 0 x = sqLen (x *ᵥ isoVec k 0) ^ (-((k : ℝ) / 2)) := by
  have : gram k 0 x (Fin.last 0) = sqLen (x *ᵥ isoVec k 0) := by
    unfold GlobalTheory.HCXi.gram
    rw [show ∀ M : Matrix (Fin ((Fin.last 0 : ℕ) + 1)) (Fin ((Fin.last 0 : ℕ) + 1)) ℂ, M.det = M 0 0 from
      fun M => Matrix.det_fin_one M, Matrix.submatrix_apply, diag_re]
    rfl
  unfold vHalf
  rw [this]
  simp
end GlobalTheory.HCXi.LeOne
