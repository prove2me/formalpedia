-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Qx8.qE_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T08:00:45.145796+00:00
-- url     : https://prove2.me/submissions/6f3c3d0a-8d21-4441-a550-2d5091ec6426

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
import Theorems.hex_1f.hex_59.Thm_Formalism_FourierDecayAlt_P_Qx8_sf_dv
import Theorems.hex_76.hex_a2.Thm_Formalism_FourierDecayAlt_P_Qx8_Sm_comm
import Theorems.hex_34.hex_07.Thm_Formalism_FourierDecayAlt_P_Qx8_GoodOp_toEnd_mul_apply
import Theorems.hex_a2.hex_77.Thm_Formalism_FourierDecayAlt_P_Qx8_sf_slice
import Theorems.hex_b6.hex_5e.Thm_Formalism_FourierDecayAlt_P_Qx8_tl_comb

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
  {i : Fin (r + 1)} {Dc : (Fin r → ℂ) → Set (Mx k r)}
namespace Formalism.FourierDecayAlt.P.Qx8
theorem _root_.solution (C : FamCtx k r z z' i Dc) (hFO : FamOps) (hP : TPreservesFF) (hT : TLinLoc) (l : Fin r)
    (j : Fin 6) (Y : ℂ) (a b : Fin 2) :
    opE (π := π) (π' := π') C hFO l j * qE C hP hT Y a b = qE C hP hT Y a b * opE C hFO l j := by
  apply LinearMap.ext
  intro Ψ
  apply FamV_ext
  intro x hx
  unfold opE qE
  rw [(good_op C hFO l j).toEnd_mul_apply C (good_alt_bis C hP hT Y a b) Ψ hx,
    (good_alt_bis C hP hT Y a b).toEnd_mul_apply C (good_op C hFO l j) Ψ hx]
  set Φ : Fn k r (Wq →L[ℂ] Wp) := (Ψ : Fn k r (Wq →L[ℂ] Wp)) with hΦ
  have hsm := Ψ.2.1.1
  have hO : IsOpen (Dc x.1) := (C.dom _ hx.1.1).1
  have hg : x.2 ∈ Glev k r i ∩ Dc x.1 := ⟨hx.2, hx.1.2⟩
  have hs0 : SmoothLev k r i (Dc x.1) (Φ x.1) := sf_slice hsm hx.1.1
  have hscal : ∀ s : ℂ, s • tL k r z z' i Y a b (Φ x.1) x.2 =
      tL k r z z' i Y a b (fun g' => s • Φ x.1 g') x.2 := fun s => (tl_smul hT hO Y a b s hs0 hg).symm
  have hcd := cd_tL (E := Wq →L[ℂ] Wp) (i := i) C.isOpen z z' Y a b
  have hder : ∀ s s₂ : ℂ,
      s • ((1 / 2 : ℂ) • (dv (Pi.single l 1) (fun c => tL k r z z' i Y a b (Φ c)) x.1 x.2 +
        s₂ • dv (Pi.single l Complex.I) (fun c => tL k r z z' i Y a b (Φ c)) x.1 x.2)) =
      tL k r z z' i Y a b (fun g' => s • ((1 / 2 : ℂ) • (dv (Pi.single l 1) Φ x.1 g' +
        s₂ • dv (Pi.single l Complex.I) Φ x.1 g'))) x.2 := by
    intro s s₂
    rw [hcd.comm _ Φ hsm x hx.1 hx.2, hcd.comm _ Φ hsm x hx.1 hx.2, smul_smul]
    have := tl_comb (z := z) (z' := z') hT hO Y a b (s * (1 / 2)) s₂ (sf_slice (sf_dv (Pi.single l 1) hsm) hx.1.1)
      (sf_slice (sf_dv (Pi.single l Complex.I) hsm) hx.1.1) hg
    rw [← this]
    simp only [smul_smul]
    rfl
  fin_cases j
  · show pOp l (fun c' => tL k r z z' i Y a b (Φ c') x.2) x.1 =
      tL k r z z' i Y a b (fun g' => pOp l (fun c' => Φ c' g') x.1) x.2
    have h := hder (x.1 l) (-Complex.I)
    simp only [pOp, if_pos hx.1.1, wirt]
    simp only [dv, neg_smul, ← sub_eq_add_neg] at h
    exact h
  · exact hscal _
  · exact hscal _
  · show pbOp l (fun c' => tL k r z z' i Y a b (Φ c') x.2) x.1 =
      tL k r z z' i Y a b (fun g' => pbOp l (fun c' => Φ c' g') x.1) x.2
    have h := hder (star (x.1 l)) Complex.I
    simp only [pbOp, if_pos hx.1.1, wirtBar]
    simp only [dv] at h
    exact h
  · exact hscal _
  · exact hscal _
end Formalism.FourierDecayAlt.P.Qx8
