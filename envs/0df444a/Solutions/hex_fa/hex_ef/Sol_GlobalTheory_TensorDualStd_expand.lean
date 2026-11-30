-- Prove2me | solution 1 for GlobalTheory.TensorDualStd.expand
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T05:32:55.916387+00:00
-- url     : https://prove2.me/submissions/efc16a07-1b0e-484c-bba2-b9faa99c1df0

import Mathlib
import Definitions.hex_33.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DifferentialOperatorBracket
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_3b.hex_48.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_TensorOpContinuousOn
import Theorems.hex_b8.hex_a4.Thm_GlobalTheory_TensorDualStd_herm_inv
import Theorems.hex_73.hex_6e.Thm_GlobalTheory_TensorDualStd_inWb_mulVec
import Theorems.hex_20.hex_8e.Thm_Formalism_FourierDecayAlt_P_FrameEntries_herm_inv
import Theorems.hex_94.hex_fd.Thm_Formalism_FourierDecayAlt_P_HermitianFormSums_complete0
import Theorems.hex_b1.hex_67.Thm_Formalism_FourierDecayAlt_P_HermitianFormSums_hzz
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_d5.hex_10.Thm_Formalism_FourierDecayAlt_P_Qx8_inWb_mulVec
import Theorems.hex_1a.hex_43.Thm_Formalism_FourierDecayAlt_P_SkewHermitianParts_complete0


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Qr Formalism.FourierDecayAlt.P
open Formalism.REAL (qdet GlRel IsHW)
noncomputable section
open GlobalTheory GlobalTheory.TensorDualStd
variable {k r : ℕ} {z : Fin (2 * r + k + 1) → ℂ}
namespace GlobalTheory.TensorDualStd
theorem _root_.solution {B : Fin k → Fin (2 * r + k + 1) → ℂ} (hz : inWb k r z) (hT : 0 < Tz k r z)
    (hB : IsFrameOf k r [z] B) {h : Mx k r} (hh : h ∈ UWset k r z) (d : Fin k) :
    h *ᵥ B d = ∑ c, herm (Hpk k r) (h *ᵥ B d) (B c) • B c := by
  refine HermitianFormSums.complete0 hz (HermitianFormSums.hzz hT) hB (inWb_mulVec hh (hB.1 d)) ?_
  have h1 := herm_inv hh (B d) z
  rw [hh.2.2] at h1
  rw [h1]
  exact hB.2.2 d z (by simp)
end GlobalTheory.TensorDualStd
