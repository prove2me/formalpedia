-- Prove2me | solution 1 for GlobalTheory.LatticeGerm.rate_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T15:02:23.382232+00:00
-- url     : https://prove2.me/submissions/2a33c0be-b847-4a3e-9e7b-9274cad6cd01

import Mathlib
import Definitions.hex_06.hex_97.Def_Formalism_HermitianCurvature_StatementTBB
import Definitions.hex_e5.hex_cb.Def_Formalism_HermitianCurvature_HerGenC
import Definitions.hex_61.hex_7c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutLimE
import Definitions.hex_6d.hex_95.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GermRateBound
import Definitions.hex_d0.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelFormsJointContinuity
import Definitions.hex_20.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StandardPairingOfHeads
import Definitions.hex_c8.hex_74.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HeadGermSmoothExtension
import Definitions.hex_25.hex_e9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadialExhaustion
import Definitions.hex_bd.hex_5d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGCongr
import Definitions.hex_dc.hex_31.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEX_UwTop
import Definitions.hex_2c.hex_c1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBCStep
import Definitions.hex_d9.hex_40.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BaseCutoffIsTruncation
import Definitions.hex_d0.hex_7a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegralBoundOfParts
import Definitions.hex_08.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LatticeSumOfCompactCoefficientPositivity
import Theorems.hex_5e.hex_dd.Thm_GlobalTheory_LatticeGerm_germ_diff_eq
import Theorems.hex_08.hex_d2.Thm_GlobalTheory_LatticeGerm_isLocPt_germPt
import Theorems.hex_43.hex_7c.Thm_GlobalTheory_LatticeGerm_np_top_gram
import Theorems.hex_16.hex_4e.Thm_GlobalTheory_LatticeGerm_top_core
import Theorems.hex_83.hex_30.Thm_Formalism_FourierDecayAlt_P_GermRateSplit_norm_sum_le_of_gram
import Theorems.hex_9c.hex_22.Thm_Formalism_FourierDecayAlt_P_GermRateSplit_top_core
import Theorems.hex_62.hex_16.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_sum
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_c6.hex_87.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_smul
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base
import Theorems.hex_80.hex_89.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_Orb_hsq
import Theorems.hex_a5.hex_f4.Thm_Formalism_FourierDecayAlt_Q_EabGlW_hsq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.QuantumDeterminants Filter Topology MeasureTheory
open scoped ComplexConjugate InnerProductSpace ENNReal ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.LatticeGerm
variable {P : M.Par} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
namespace GlobalTheory.LatticeGerm
theorem _root_.solution (p : KB.Pl P Wp Wq) {nn : ℝ → ℝ} (hnn : ∀ y, 0 < nn y) {F : B.Mat P.k P.r → (Wq →L[ℂ] Wp)}
    (hF : KB.CptCoef p.T.base F) {Cb : ℝ} (hCb : KB.InDDplus2 P p.l0 p.T.base Cb p.Θ) (b s : ℕ) (hb : 1 ≤ b)
    (hs : 2 ≤ s) (hi : b + s - 1 = P.r + 1) (w : List C.Letter) (hw : KB.CutWord P p.l0 w)
    (h : C.LPt) (hh : D.IsLocPt h (b - 1)) : RateAt p nn F b s w h := by
  intro H _ _ _ Vec hVec K hK hK0
  obtain ⟨m, rfl⟩ : ∃ m, s = m + 2 := ⟨s - 2, by omega⟩
  obtain ⟨I, hI, c, Fi, L, hc, hFi, hgram⟩ := np_top_gram p hnn hF hCb w hw
  choose Ci hCi using fun i => top_core p nn w (hFi i) m h hh.1 (by rw [hh.2]; omega) K hK hK0
  refine ⟨∑ i, √(c i) * ‖L i‖ * Ci i, fun x hx D hD => ?_⟩
  have hD0 : D ≠ 0 := fun h0 => hK0 (h0 ▸ hD)
  rw [germ_diff_eq (m + 2) hs Vec h x D hD0]
  have h2 := GermRateSplit.norm_sum_le_of_gram (TBB.NP p nn F (b + (m + 2) - 1) w) Vec hVec c hc
    (fun i a => (omTop p nn w a : ℂ) • L i (p.V (Fi i) a))
    (Finset.insertNone (G.rootSet (m + 2) ((-1) ^ (m + 2 + 1) * D))) (FormNormSumIdentities.PPt (m + 2) h x D) (by
      intro j hj l hl
      have hPj := isLocPt_germPt (m + 2) hs b hb h hh x D hx hD0 j hj
      have hPl := isLocPt_germPt (m + 2) hs b hb h hh x D hx hD0 l hl
      rw [hi] at hPj hPl ⊢
      exact hgram _ _ hPj hPl) (co (m + 2) x)
  refine h2.trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have e : ∑ j ∈ Finset.insertNone (G.rootSet (m + 2) ((-1) ^ (m + 2 + 1) * D)), conj (co (m + 2) x j) •
        ((omTop p nn w (FormNormSumIdentities.PPt (m + 2) h x D j) : ℂ) • L i (p.V (Fi i) (FormNormSumIdentities.PPt (m + 2) h x D j))) =
      L i (∑ j ∈ Finset.insertNone (G.rootSet (m + 2) ((-1) ^ (m + 2 + 1) * D)),
        (conj (co (m + 2) x j) * (omTop p nn w (FormNormSumIdentities.PPt (m + 2) h x D j) : ℂ)) •
          p.V (Fi i) (FormNormSumIdentities.PPt (m + 2) h x D j)) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_smul]
  rw [e]
  have h3 := hCi i x hx D hD
  have hsq := Real.sqrt_nonneg (c i)
  refine (mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_left h3 (norm_nonneg _))) hsq).trans_eq ?_
  ring
end GlobalTheory.LatticeGerm
