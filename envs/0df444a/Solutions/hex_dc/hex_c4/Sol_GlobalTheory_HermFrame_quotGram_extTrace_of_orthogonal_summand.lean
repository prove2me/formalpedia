-- Prove2me | solution 1 for GlobalTheory.HermFrame.quotGram_extTrace_of_orthogonal_summand
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T05:27:01.746637+00:00
-- url     : https://prove2.me/submissions/28cb6b6e-0a51-4e52-a1cd-af4f320bb215

import Mathlib
import Definitions.hex_c1.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsFlagModelHermSum
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_68.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubmatrixSchurComplementCompat
import Theorems.hex_9b.hex_07.Thm_GlobalTheory_HermFrame_summandMat_conjTranspose_mul
import Theorems.hex_62.hex_2b.Thm_GlobalTheory_HermFrame_subGram_transpose_mul_summandMat
import Theorems.hex_27.hex_e8.Thm_GlobalTheory_HermFrame_quotGram_eq_of_summand
import Theorems.hex_cd.hex_50.Thm_GlobalTheory_HermFrame_orthCoeff_eq_of_summand
import Theorems.hex_bc.hex_5a.Thm_GlobalTheory_HermFrame_extForm_eq_mdbar
import Theorems.hex_3f.hex_31.Thm_GlobalTheory_HermFrame_mdbar_summandMat_mul
import Theorems.hex_cb.hex_87.Thm_GlobalTheory_HermFrame_adj_mul_summandMat
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_31.hex_97.Thm_GlobalTheory_AmpleLocal_Gen_mono
import Theorems.hex_5b.hex_81.Thm_GlobalTheory_AmpleLocal_Pack_mono
import Theorems.hex_5b.hex_11.Thm_GlobalTheory_AmpleLocal_Sc_mono
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_7e.hex_f2.Thm_GlobalTheory_DiffVanish_mono
import Theorems.hex_c4.hex_f5.Thm_GlobalTheory_HermFrame_OneFormBound_mono
import Theorems.hex_8d.hex_8c.Thm_GlobalTheory_HermFrame_TwoFormBound_mono
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_18.hex_a9.Thm_GlobalTheory_IsPshC2On_mono
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
import Theorems.hex_be.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_mono
import Theorems.hex_f5.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_mono
import Theorems.hex_27.hex_8f.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.VB
open GlobalTheory GlobalTheory.HermFrame
open Matrix
namespace GlobalTheory.HermFrame
theorem _root_.solution :
    ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] (m m' t l : Type) [Fintype m] [Fintype m'] [Fintype t] [Fintype l] [DecidableEq m] [DecidableEq m'] [DecidableEq t] [DecidableEq l] (e : m' ⊕ t ≃ m), (∀ (K : Matrix (m ⊕ l) (m ⊕ l) ℂ) (K' : Matrix (m' ⊕ l) (m' ⊕ l) ℂ), K.submatrix (Sum.map (fun a => e (Sum.inl a)) id) (Sum.map (fun a => e (Sum.inl a)) id) = K' → (∀ (a : m' ⊕ l) (b : t), K (Sum.map (fun a => e (Sum.inl a)) id a) (Sum.inl (e (Sum.inr b))) = 0 ∧ K (Sum.inl (e (Sum.inr b))) (Sum.map (fun a => e (Sum.inl a)) id a) = 0) → IsUnit (GlobalTheory.HermFrame.subGram K).det → GlobalTheory.HermFrame.quotGram K = GlobalTheory.HermFrame.quotGram K') ∧ ∀ (K : V → Matrix (m ⊕ l) (m ⊕ l) ℂ) (K' : V → Matrix (m' ⊕ l) (m' ⊕ l) ℂ) (z : V), (∀ᶠ x in nhds z, (K x).submatrix (Sum.map (fun a => e (Sum.inl a)) id) (Sum.map (fun a => e (Sum.inl a)) id) = K' x ∧ (∀ (a : m' ⊕ l) (b : t), K x (Sum.map (fun a => e (Sum.inl a)) id a) (Sum.inl (e (Sum.inr b))) = 0 ∧ K x (Sum.inl (e (Sum.inr b))) (Sum.map (fun a => e (Sum.inl a)) id a) = 0) ∧ IsUnit (GlobalTheory.HermFrame.subGram (K x)).det) → GlobalTheory.HermFrame.extTrace K z = GlobalTheory.HermFrame.extTrace K' z := by
  intro V _ _ _ _ m m' t l _ _ _ _ _ _ _ _ e
  refine ⟨fun K K' hK h0 hu => quotGram_eq_of_summand hK h0 hu, fun K K' z h => ?_⟩
  obtain ⟨hK, h0, hu⟩ := h.self_of_nhds
  have hβ : ∀ η, extForm K z η = summandMat e * extForm K' z η := fun η => by
    rw [extForm_eq_mdbar, extForm_eq_mdbar, ← mdbar_summandMat_mul]
    refine mdbar_congr (h.mono fun x hx => ?_) η
    rw [orthCoeff_eq_of_summand hx.1 hx.2.1 hx.2.2, Matrix.mul_neg]
  funext ξ η
  rw [extTrace, extTrace, extFormAdj, extFormAdj, quotGram_eq_of_summand hK h0 hu, hβ, hβ,
    adj_mul_summandMat (summandMat_conjTranspose_mul e)
      (subGram_transpose_mul_summandMat hK h0)]
end GlobalTheory.HermFrame
