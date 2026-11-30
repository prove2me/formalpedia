-- Prove2me | solution 1 for GlobalTheory.HCXi.LeOne.col_facts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T07:42:04.049293+00:00
-- url     : https://prove2.me/submissions/abf5e9cf-2028-4a2e-b22d-399fbc8df07d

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
import Theorems.hex_ab.hex_d5.Thm_GlobalTheory_HCXi_FrameOrth_frame_orthonormal_isotropic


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
theorem _root_.solution (k r : ℕ) (hk : 1 ≤ k) (a : Fin (r + 1)) :
    herm (Hpk k r) (fvec k r (isoVec k r) a) (fvec k r (isoVec k r) a) = 0 ∧
      sqLen (fvec k r (isoVec k r) a) = 1 := by
  obtain ⟨h1, h2⟩ := GlobalTheory.HCXi.FrameOrth.frame_orthonormal_isotropic k r hk
  constructor
  · have := congrFun (congrFun h2 a) a
    rw [Matrix.mul_assoc] at this
    exact this
  · have := diag_re (frame k r) a
    rw [h1] at this
    rw [Matrix.one_apply_eq, Complex.one_re] at this
    exact this.symm
end GlobalTheory.HCXi.LeOne
