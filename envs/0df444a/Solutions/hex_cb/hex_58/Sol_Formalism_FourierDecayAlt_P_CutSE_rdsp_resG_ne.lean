-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutSE.rdsp_resG_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T14:16:13.73852+00:00
-- url     : https://prove2.me/submissions/355617e2-92da-43dc-9c21-ed708fb51dd8

import Definitions.hex_ab.hex_d5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDIdentSpec
import Definitions.hex_74.hex_95.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDBeta
import Definitions.hex_5a.hex_e7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDResRad
import Definitions.hex_b2.hex_27.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CompactSupportInClassGeneral
import Definitions.hex_76.hex_91.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDSPair
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped Matrix
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
namespace Formalism.FourierDecayAlt.P.CutSE
theorem _root_.solution (J : B.Mat k r → (Wq →L[ℂ] Wp)) (x : (Fin r → ℂ) × Mx k r)
    (h : resG k r (Fin.last r) J x.1 x.2 ≠ 0) : J (eR k r x) ≠ 0 := by
  intro h0
  apply h
  show _ • J (eR k r x) = 0
  rw [h0, smul_zero]
end Formalism.FourierDecayAlt.P.CutSE
