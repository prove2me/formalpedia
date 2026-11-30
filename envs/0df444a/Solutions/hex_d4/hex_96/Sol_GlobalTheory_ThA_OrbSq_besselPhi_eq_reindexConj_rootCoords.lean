-- Prove2me | solution 1 for GlobalTheory.ThA.OrbSq.besselPhi_eq_reindexConj_rootCoords
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T05:26:28.729202+00:00
-- url     : https://prove2.me/submissions/b4107931-5131-49fe-8523-001393512a06

import Mathlib
import Definitions.hex_83.hex_ba.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeadMinorK
import Definitions.hex_eb.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_Admissible
import Definitions.hex_7a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ThresholdProductsBounded
import Definitions.hex_bb.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegrableUnipotentNormRpowNeg
import Definitions.hex_e7.hex_b7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentLevelZeroEqOne
import Definitions.hex_16.hex_64.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsOrbQuotWithDensity
import Definitions.hex_cc.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrbitalSquareEqHilbertSchmidtNormalisedVector
import Theorems.hex_70.hex_50.Thm_GlobalTheory_ThA_OrbSq_cjE_apply
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_36.hex_3e.Thm_PI_StabPairsW_herm_es


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.MainNotions.S GlobalTheory.ThA Formalism.QuantumDeterminants MeasureTheory Matrix
open GlobalTheory GlobalTheory.ThA GlobalTheory.ThA.OrbSq
open Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Dx2
variable {k r : ℕ} (L : LocBessel k r) (Bs : B.RealPlaceData k r L.Wp L.Wq)
namespace GlobalTheory.ThA.OrbSq
theorem _root_.solution (hz : Bs.z = L.z) (γ : Point ℂ (r + 1)) (x : Mt k r) :
    Rad.phi0 Bs (permOf γ) x = cjE (rootEquiv γ) (rootCoords k r L.z γ x) := by
  funext q
  rw [cjE_apply]
  have hq : q.1.2.val < r := by have h1 := q.2.1; have h2 := q.1.1.isLt; rw [Fin.lt_def] at h1; omega
  show star (C2.uMap k r Bs.z (Matrix.of x) q.1.2 q.1.1) = star (flagMat k r L.z (Matrix.of x) q.1.2 q.1.1)
  unfold C2.uMap flagMat
  rw [dif_pos hq, dif_pos hq, hz]
  exact congrArg star (DF.herm_es _ _)
end GlobalTheory.ThA.OrbSq
