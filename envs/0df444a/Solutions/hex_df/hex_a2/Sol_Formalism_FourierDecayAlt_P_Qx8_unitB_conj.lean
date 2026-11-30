-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Qx8.unitB_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T04:44:26.535279+00:00
-- url     : https://prove2.me/submissions/0f1e1c61-3ebd-4496-bddf-816a30f112b3

import Definitions.hex_fe.hex_32.Def_Formalism_HermitianCurvature_StatementQ
import Definitions.hex_12.hex_62.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TransferRtt
import Definitions.hex_db.hex_db.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GBasic
import Definitions.hex_93.hex_11.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_UnitaryWeylNormalHolds
import Definitions.hex_87.hex_64.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CartanInvolutionConjTransposeMul
import Definitions.hex_e2.hex_b9.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ComplexifiedDerivativeCommutator
import Definitions.hex_6e.hex_32.Def_Formalism_FormalDegreeBessel_FinalWR
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_60.hex_b2.Def_Formalism_YangianSpanCharacter_YangianRelationFirst
import Definitions.hex_01.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FirstEmbeddingOne
import Definitions.hex_23.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularisedPairingViaPhase
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_ff.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TwoByOneBlock
import Definitions.hex_48.hex_26.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GammaFamilyCommuteGenerators
import Definitions.hex_49.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterlaceSignTwo
import Definitions.hex_67.hex_26.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MulIntegralStatement
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Theorems.hex_c2.hex_d7.Thm_Formalism_FourierDecayAlt_P_Qx8_herm_UH
import Theorems.hex_cb.hex_59.Thm_Formalism_FourierDecayAlt_P_Qx8_unitB_mulVec
import Theorems.hex_bd.hex_98.Thm_Formalism_FourierDecayAlt_P_Qx8_mat_ext
import Theorems.hex_a5.hex_b4.Thm_Formalism_FourierDecayAlt_P_Qx8_inv_mulVec_uh
import Theorems.hex_26.hex_7a.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_herm_UH


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset MeasureTheory
open scoped ContDiff InnerProductSpace
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Qx8
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.Qx8
theorem _root_.solution {m : ℕ} (Bs : Fin m → Fin (2 * r + k + 1) → ℂ) (a b : Fin m) {g : Mx k r}
    (hg : g ∈ UH (Hpk k r)) :
    g * unitB (Hpk k r) Bs a b * g⁻¹ = unitB (Hpk k r) (fun a => g *ᵥ Bs a) a b := by
  apply mat_ext
  intro v
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, unitB_mulVec, unitB_mulVec, Matrix.mulVec_smul]
  congr 1
  conv_rhs => rw [← inv_mulVec_uh hg v]
  rw [herm_UH hg]
end Formalism.FourierDecayAlt.P.Qx8
