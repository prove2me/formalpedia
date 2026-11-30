-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Qx8.ME_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T09:20:49.351058+00:00
-- url     : https://prove2.me/submissions/03f6109e-3e5e-4238-8683-0c1669d420b3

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
import Theorems.hex_05.hex_c2.Thm_P2M_Formalism_FourierDecayAlt_P_Qx8_isDet_Tm__815bf4ab6c7d
import Theorems.hex_3d.hex_b2.Thm_Formalism_FourierDecayAlt_P_Qx8_opE_comm
import Theorems.hex_ae.hex_2b.Thm_Formalism_FourierDecayAlt_P_Qx8_opE_weyl
import Theorems.hex_fe.hex_e5.Thm_Formalism_FourierDecayAlt_P_Qx8_opE_weyls
import Theorems.hex_f3.hex_fa.Thm_Formalism_FourierDecayAlt_P_Qx8_qE_comm
import Theorems.hex_45.hex_d9.Thm_Formalism_FourierDecayAlt_P_Qx8_Tm_comm
import Theorems.hex_95.hex_60.Thm_Formalism_FourierDecayAlt_P_Qx8_mul_entry_comm
import Theorems.hex_99.hex_11.Thm_Formalism_FourierDecayAlt_P_W_isDet_mul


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
open Topology Formalism.YangianSpanCharacter.T
variable {k r : ℕ} {z z' : Fin (2 * r + k + 1) → ℂ} {Wp Wq : Type} [NormedAddCommGroup Wp] [NormedSpace ℂ Wp]
  [NormedAddCommGroup Wq] [NormedSpace ℂ Wq] {π : Mx k r → (Wp →L[ℂ] Wp)} {π' : Mx k r → (Wq →L[ℂ] Wq)}
variable {i : Fin (r + 1)} {Dc : (Fin r → ℂ) → Set (Mx k r)}
namespace Formalism.FourierDecayAlt.P.Qx8
theorem _root_.solution (C : FamCtx k r z z' i Dc) (hFO : FamOps) (hP : TPreservesFF) (hT : TLinLoc) (l : Fin r) (q : ℂ → ℂ)
    (hq : W.IsDet (QmE (π := π) (π' := π') C hP hT) q) : W.IsDet (ME (π := π) (π' := π') C hFO hP hT l) q := by
  have hQO : ∀ (j : Fin 6) (Y : ℂ) (a b : Fin 2),
      QmE (π := π) (π' := π') C hP hT Y a b * opE C hFO l j = opE C hFO l j * QmE C hP hT Y a b :=
    fun j Y a b => (qE_comm C hFO hP hT l j Y a b).symm
  have h1 : W.EntriesCommute (QmE (π := π) (π' := π') C hP hT) (TrE C hFO l) := by
    intro Y Y' a b c d
    exact Tm_comm (hQO 0 Y a b) (hQO 1 Y a b) (hQO 2 Y a b) Y' c d
  have d1 := P.W.isDet_mul _ _ q (fun _ => 1) hq (isDet_Tm' (opE_weyl (π := π) (π' := π') C hFO l)) h1
  have hh : ∀ j j' : Fin 6, ¬ holoIdx j → holoIdx j' →
      opE (π := π) (π' := π') C hFO l j' * opE C hFO l j = opE C hFO l j * opE C hFO l j' :=
    fun j j' h h' => opE_comm C hFO l j' j ⟨fun _ => h, fun _ => h'⟩
  have n3 : ¬ holoIdx 3 := by unfold holoIdx; decide
  have n4 : ¬ holoIdx 4 := by unfold holoIdx; decide
  have n5 : ¬ holoIdx 5 := by unfold holoIdx; decide
  have y0 : holoIdx 0 := by unfold holoIdx; decide
  have y1 : holoIdx 1 := by unfold holoIdx; decide
  have y2 : holoIdx 2 := by unfold holoIdx; decide
  have hsT : ∀ (Y Y' : ℂ) (a b c d : Fin 2), TrE (π := π) (π' := π') C hFO l Y' c d * TsE C hFO l Y a b =
      TsE C hFO l Y a b * TrE C hFO l Y' c d := by
    intro Y Y' a b c d
    refine Tm_comm ?_ ?_ ?_ Y a b
    · rw [mul_neg, neg_mul]
      congr 1
      exact (Tm_comm (hh 3 0 n3 y0).symm (hh 3 1 n3 y1).symm (hh 3 2 n3 y2).symm Y' c d).symm
    · rw [mul_neg, neg_mul]
      congr 1
      exact (Tm_comm (hh 5 0 n5 y0).symm (hh 5 1 n5 y1).symm (hh 5 2 n5 y2).symm Y' c d).symm
    · rw [mul_neg, neg_mul]
      congr 1
      exact (Tm_comm (hh 4 0 n4 y0).symm (hh 4 1 n4 y1).symm (hh 4 2 n4 y2).symm Y' c d).symm
  have hsQ : ∀ (Y Y' : ℂ) (a b c d : Fin 2), QmE (π := π) (π' := π') C hP hT Y' c d * TsE C hFO l Y a b =
      TsE C hFO l Y a b * QmE C hP hT Y' c d := by
    intro Y Y' a b c d
    refine Tm_comm ?_ ?_ ?_ Y a b
    · rw [mul_neg, neg_mul, hQO]
    · rw [mul_neg, neg_mul, hQO]
    · rw [mul_neg, neg_mul, hQO]
  have h2 : W.EntriesCommute (TsE (π := π) (π' := π') C hFO l) (fun Y => QmE C hP hT Y * TrE C hFO l Y) := by
    intro Y Y' a b c d
    exact mul_entry_comm (fun c d => (hsQ Y Y' a b c d).symm) (fun c d => (hsT Y Y' a b c d).symm) c d
  have d2 := P.W.isDet_mul _ _ (fun _ => 1) _ (isDet_Tm' (opE_weyls (π := π) (π' := π') C hFO l)) d1 h2
  have e : (fun Y => (1 : ℂ) * (q Y * 1)) = q := by funext Y; ring
  rw [e] at d2
  exact d2
end Formalism.FourierDecayAlt.P.Qx8
