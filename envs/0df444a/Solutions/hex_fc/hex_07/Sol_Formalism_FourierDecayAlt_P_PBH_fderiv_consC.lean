-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBH.fderiv_consC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T19:28:34.51361+00:00
-- url     : https://prove2.me/submissions/c86ce2d3-ca81-4713-a63a-a0344dd7624c

import Definitions.hex_84.hex_55.Def_Formalism_HermitianCurvature_StatementHeads
import Definitions.hex_eb.hex_41.Def_Formalism_HermitianCurvature_RealInputsClosedAdmissibleSettings
import Definitions.hex_da.hex_6c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelsOfBuiltSetting
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_9f.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LiftVectorZeroBlock
import Theorems.hex_4f.hex_a1.Thm_Formalism_FourierDecayAlt_P_PBH_hasFDerivAt_consC
import Theorems.hex_da.hex_46.Thm_Formalism_FourierDecayAlt_P_PBH_insL_single
import Theorems.hex_60.hex_93.Thm_Formalism_FourierDecayAlt_P_Mx7_shS
import Theorems.hex_9e.hex_93.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_comp
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBH
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k ρ : ℕ}
variable {Wp Wq : Type*} [NormedAddCommGroup Wp] [NormedSpace ℂ Wp] [NormedAddCommGroup Wq] [NormedSpace ℂ Wq]
namespace Formalism.FourierDecayAlt.P.PBH
theorem _root_.solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (t : ℂ) (f : (Fin (1 + ρ) → ℂ) → E)
    (c : Fin ρ → ℂ) (hf : DifferentiableAt ℝ f (consC t c)) (l : Fin ρ) (x : ℂ) :
    fderiv ℝ (fun c' => f (consC t c')) c (Pi.single l x) = fderiv ℝ f (consC t c) (Pi.single (shS l) x) := by
  have h := hf.hasFDerivAt.comp c (hasFDerivAt_consC t c)
  rw [show (fun c' => f (consC t c')) = f ∘ consC t from rfl, h.fderiv, ContinuousLinearMap.comp_apply, insL_single]
end Formalism.FourierDecayAlt.P.PBH
