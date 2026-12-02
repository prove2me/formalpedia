-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.PBM.ell_conj_UW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T18:17:51.090451+00:00
-- url     : https://prove2.me/submissions/ee826b8c-1190-445e-8fee-b0df755a950d

import Definitions.hex_eb.hex_41.Def_Formalism_HermitianCurvature_RealInputsClosedAdmissibleSettings
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_21.hex_b3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ConjugationContinuousOnInvertible
import Definitions.hex_d0.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OppositeWeylSubgroupClosed
import Definitions.hex_02.hex_f5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HeisenbergLeviConjugationMeasure
import Definitions.hex_ff.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TwoByOneBlock
import Definitions.hex_70.hex_6d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MulVecBvecApply
import Theorems.hex_4b.hex_ab.Thm_Formalism_FourierDecayAlt_P_PBM_mulVec_bvec_apply
import Theorems.hex_5a.hex_1c.Thm_Formalism_FourierDecayAlt_P_PBM_uw_inv_mulVec_eI

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBM
open Formalism.FourierDecayAlt.P.Dx2.Tower
variable {k j ρ : ℕ}
namespace Formalism.FourierDecayAlt.P.PBM
theorem _root_.solution {r : ℕ} (Z : Fin (2 * r + k + 1) → ℂ) (E : B.Mat k r) (hE : E ∈ UWset k r Z)
    (g : B.Mat k r) : ell k r Z (E⁻¹ * g * E) = ell k r Z g := by
  unfold ell
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs with h
  · rw [show (E⁻¹ * g * E) (eI k r a) (eI k r ⟨a.val + 1, h⟩) =
        ((E⁻¹ * g * E) *ᵥ bvec (eI k r ⟨a.val + 1, h⟩)) (eI k r a) from (mulVec_bvec_apply _ _ _).symm,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, (hE.2.1 _).1, uw_inv_mulVec_eI Z E hE, mulVec_bvec_apply]
  · rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hE.2.2, uw_inv_mulVec_eI Z E hE]
end Formalism.FourierDecayAlt.P.PBM
