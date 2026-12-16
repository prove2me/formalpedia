-- Prove2me | solution 1 for GlobalTheory.LineNorm.Glue.isChart_of_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T22:06:58.294487+00:00
-- url     : https://prove2.me/submissions/fa6dbfa3-de76-4d51-b40d-b0b2e030b3e0

import Mathlib
import Definitions.hex_41.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFlagFrame
import Definitions.hex_f9.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsModelRefinementGeneratingStatement
import Definitions.hex_b5.hex_10.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RegularOfValuationBoundedAtPointsStatement
import Definitions.hex_3a.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ModelFunctionFieldCompatibility
import Definitions.hex_c4.hex_71.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RingKrullDimLeOfIsAlgebraic
import Definitions.hex_ae.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValAtAlgebraMap
import Definitions.hex_5c.hex_af.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FromModelOfLocMax
import Theorems.hex_2e.hex_14.Thm_GlobalTheory_LineNorm_Glue_below_mem
import Theorems.hex_8d.hex_03.Thm_GlobalTheory_LineNorm_Glue_unitAt_of_isEqn
import Theorems.hex_01.hex_e3.Thm_GlobalTheory_LineNorm_Glue_w_le_one
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_16.hex_a5.Thm_GlobalTheory_Adelic_projSys_gen_mem
import Theorems.hex_d5.hex_48.Thm_GlobalTheory_AnalyticHom_val_mul
import Theorems.hex_98.hex_9b.Thm_GlobalTheory_FamRep_IsTM_congr
import Theorems.hex_11.hex_64.Thm_GlobalTheory_Frames_Model_FrameRing_injective
import Theorems.hex_a9.hex_1d.Thm_GlobalTheory_GeneratorFunctor_Pt_congr
import Theorems.hex_5e.hex_a3.Thm_GlobalTheory_GeneratorLaw_Rep_congr
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_d5.hex_bd.Thm_GlobalTheory_IsCoaction_injective
import Theorems.hex_92.hex_eb.Thm_GlobalTheory_LevCover_ClopenCond_congr
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_44.hex_9f.Thm_GlobalTheory_ProjVar_PosCurrent_congr
import Theorems.hex_a2.hex_aa.Thm_GlobalTheory_ProjVar_Var_mPsh_congr
import Theorems.hex_a1.hex_49.Thm_GlobalTheory_ProjVar_Var_val_mul
import Theorems.hex_d5.hex_97.Thm_GlobalTheory_PullIso_val_mul
import Theorems.hex_a5.hex_aa.Thm_GlobalTheory_RelExp_HolAt_congr
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_11.hex_ca.Thm_GlobalTheory_ThetaCompare_Reg_congr
import Theorems.hex_66.hex_87.Thm_GlobalTheory_Toroidal_IsMonomial_nonneg
import Theorems.hex_c6.hex_f9.Thm_GlobalTheory_TrueGeo_OfModel_valAt_mul
import Theorems.hex_3f.hex_07.Thm_GlobalTheory_TrueGeo_SmallSec_valAt_mul
import Theorems.hex_a7.hex_ad.Thm_GlobalTheory_TwistZero_Triv_congr
import Theorems.hex_21.hex_88.Thm_GlobalTheory_UT_CoefField_HE_congr
import Theorems.hex_92.hex_2d.Thm_GlobalTheory_UT_CoefVal_HV_congr
import Theorems.hex_d8.hex_30.Thm_GlobalTheory_UT_SymFrame_GRep_congr
import Theorems.hex_71.hex_08.Thm_GlobalTheory_UU_BoxSec_Rep_congr
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
import Theorems.hex_9a.hex_8a.Thm_GlobalTheory_UnifPullRig_CompatAlong_stalk
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_UnifPullRig_RigAlong_stalk
import Theorems.hex_67.hex_72.Thm_GlobalTheory_WeilExp_val_mul
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_67.hex_8c.Thm_GlobalTheory_ZH_RatModel_val_mul
import Theorems.hex_10.hex_32.Thm_GlobalTheory_ZH_TwSec_Cob_congr
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_0d.hex_b0.Thm_GlobalTheory_ZJ_TestNorm_gen_mem
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.TrueGeo GlobalTheory.Cartier GlobalTheory.ProjVar
open GlobalTheory.LineNorm GlobalTheory.TrueGeo.SmallSec
open GlobalTheory GlobalTheory.LineNorm GlobalTheory.LineNorm.Glue
variable {F : Type} [Field F] [NumberField F] {Y : Var F}
variable {Δ : Y.Dv} {t : Y.X → Y.Fnˣ} {φ : PtFn Y}
namespace GlobalTheory.LineNorm.Glue
theorem _root_.solution (ht : ∀ y, Δ.IsEqn y (t y)) {M N : TrueGeo.Model Y} (π : N.X ⟶ M.X) (hπ : N.j ≫ π = M.j)
    {V : M.X.Opens} {d n : ℕ} {s : Fin n → Y.Fn} (hs : Generates M t V d s)
    (hφ : ∀ (v : HeightOneSpectrum (𝓞 F)) (e : Ext v) (y : AlgPt Y) (yt : Sp e.O ⟶ M.X),
      spMap e.O.subtype ≫ yt = y.1 ≫ M.j → ⊤ ≤ yt ⁻¹ᵁ V →
      (d : ℝ) * φ v e y = Real.log (⨆ i, e.w (valAt y.1 (s i * (((t (below y.1))⁻¹ ^ d : Y.Fnˣ) : Y.Fn)))))
    {i : Fin n} {W : N.X.Opens} (hi : s i ≠ 0)
    (hg : ∀ k, ∃ g : Γ(N.X, W), ∀ h : genericPoint Y.X ∈ N.j ⁻¹ᵁ W,
      fnOf (N.j ⁻¹ᵁ W) h (N.j.app W g) * s i = s k) :
    IsChart N Δ t φ d (W ⊓ π ⁻¹ᵁ V) (Units.mk0 (s i) hi) := by
  have hV (y : Y.X) (hy : N.j y ∈ W ⊓ π ⁻¹ᵁ V) : M.j y ∈ V := by rw [← hπ]; exact hy.2
  have e₀ (y : Y.X) : (((t y)⁻¹ ^ d * Units.mk0 (s i) hi : Y.Fnˣ) : Y.Fn) =
      s i * (((t y)⁻¹ ^ d : Y.Fnˣ) : Y.Fn) := by rw [Units.val_mul, mul_comm]; rfl
  refine ⟨fun y hy => (unitAt_of_isEqn ht).2 ?_, fun v e y yt hc hW => ?_⟩
  · obtain ⟨h₁, k, hk⟩ := hs y (hV y hy)
    obtain ⟨g, hg⟩ := hg k
    have hy' : y ∈ N.j ⁻¹ᵁ W := hy.1
    obtain ⟨a, ha⟩ := regAt_fnOf hy' (gen_mem hy') (N.j.app W g)
    obtain ⟨b, hb⟩ := h₁ i
    obtain ⟨c, hu, hc⟩ := hk
    rw [← hg (gen_mem hy'), mul_assoc, ← ha, ← hb, ← map_mul] at hc
    obtain rfl := IsFractionRing.injective (Y.X.presheaf.stalk y) Y.X.functionField hc
    rw [e₀]
    exact ⟨b, isUnit_of_mul_isUnit_right hu, hb⟩
  · have hb := below_mem N hc hW
    have hb' : below y.1 ∈ N.j ⁻¹ᵁ W := hb.1
    rw [hφ v e y (yt ≫ π) (by rw [← Category.assoc, hc, Category.assoc, hπ]) (fun p hp => (hW hp).2), e₀]
    congr 1
    have : Nonempty (Fin n) := ⟨i⟩
    refine le_antisymm (ciSup_le fun k => ?_) (le_ciSup (f := fun k =>
      e.w (valAt y.1 (s k * (((t (below y.1))⁻¹ ^ d : Y.Fnˣ) : Y.Fn)))) (Finite.bddAbove_range _) i)
    obtain ⟨g, hg⟩ := hg k
    rw [← hg (gen_mem hb'), mul_assoc, valAt_mul (regAt_fnOf hb' _ _) ((hs _ (hV _ hb)).1 i), map_mul]
    exact mul_le_of_le_one_left (e.w.nonneg _) (w_le_one N hc (fun p hp => (hW hp).1) g _)
end GlobalTheory.LineNorm.Glue
