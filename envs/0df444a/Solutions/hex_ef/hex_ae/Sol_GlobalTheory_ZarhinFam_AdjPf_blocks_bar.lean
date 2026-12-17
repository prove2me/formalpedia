-- Prove2me | solution 1 for GlobalTheory.ZarhinFam.AdjPf.blocks_bar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T18:25:27.934795+00:00
-- url     : https://prove2.me/submissions/886d7625-0156-414e-b3f3-ccd92f5ff96d

import Mathlib
import Definitions.hex_46.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KappaOK
import Definitions.hex_15.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_AbelianSchemeIdPowFiniteEtaleSurjective
import Definitions.hex_43.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZarhinOrderActionRosatiAdjoint
import Theorems.hex_91.hex_c1.Thm_GlobalTheory_ZarhinFam_AdjPf_mul_form_eq
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_ec.hex_c8.Thm_GlobalTheory_Degen_FormOnto_Rel_form
import Theorems.hex_4a.hex_60.Thm_GlobalTheory_Degen_FormalEmb_Rel_form
import Theorems.hex_64.hex_c5.Thm_GlobalTheory_FormCorr_Rel_form
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_61.hex_f8.Thm_GlobalTheory_MatrixBundle_form_transpose
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_PsiScalIn_key
import Theorems.hex_ac.hex_71.Thm_GlobalTheory_SW_TransComp_key
import Theorems.hex_b0.hex_21.Thm_GlobalTheory_Unif_PolyStep_Rel_form
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_24.hex_4d.Thm_GlobalTheory_ZarhinFam_formInv_mul_form
import Theorems.hex_00.hex_e2.Thm_GlobalTheory_ZarhinFam_form_transpose
import Theorems.hex_45.hex_be.Thm_ReciprocityTheory_ChartRestriction_G_FD_BlockIdentityExpansion_key
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.SiegelTor GlobalTheory.EndLoc
open GlobalTheory.CechPic GlobalTheory.AbDual
open GlobalTheory GlobalTheory.ZarhinFam GlobalTheory.ZarhinFam.AdjPf
open Matrix
namespace GlobalTheory.ZarhinFam.AdjPf
theorem _root_.solution {d : ℕ} (hd : 0 < d) (N : ord d) :
    bA (bar d N : Matrix _ _ ℤ) + bC (bar d N : Matrix _ _ ℤ) * quat d = (bA N + bC N * quat d)ᵀ ∧
    bA (bar d N : Matrix _ _ ℤ) * (quat d)ᵀ + (d : ℤ) • bC (bar d N : Matrix _ _ ℤ) =
      ((d : ℤ) • bB d N + bE N * quat d)ᵀ ∧
    (d : ℤ) • bB d (bar d N : Matrix _ _ ℤ) + bE (bar d N : Matrix _ _ ℤ) * quat d =
      (bA N * (quat d)ᵀ + (d : ℤ) • bC N)ᵀ ∧
    bB d (bar d N : Matrix _ _ ℤ) * (quat d)ᵀ + bE (bar d N : Matrix _ _ ℤ) = (bB d N * (quat d)ᵀ + bE N)ᵀ := by
  have key : (bar d N : Matrix _ _ ℤ) * form d = ((N : Matrix _ _ ℤ) * form d)ᵀ := by
    rw [bar_coe, Matrix.mul_assoc, formInv_mul_form hd, Matrix.mul_one, Matrix.transpose_mul, form_transpose]
  rw [mul_form_eq (bar d N).2, mul_form_eq N.2, fromBlocks_transpose, fromBlocks_inj] at key
  obtain ⟨k₁, k₂, k₃, k₄⟩ := key
  refine ⟨k₁, k₂, k₃, ?_⟩
  rw [Matrix.transpose_smul] at k₄
  exact smul_right_injective _ (by exact_mod_cast hd.ne') k₄
end GlobalTheory.ZarhinFam.AdjPf
