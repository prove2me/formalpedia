-- Prove2me | solution 1 for GlobalTheory.RowTest.ColField.coeff_map_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-18T03:10:47.856107+00:00
-- url     : https://prove2.me/submissions/d70a044a-2674-4e89-a336-17c33f43417e

import Mathlib
import Definitions.hex_e4.hex_db.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_FormulaAt
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_fa.hex_84.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_FkMapInitMinor
import Definitions.hex_3d.hex_58.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAdelicReadingDecoratedLatticeForms
import Definitions.hex_07.hex_76.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_MemHalfCosetSelf
import Definitions.hex_c3.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TopRowNormalisedKernelChainPreservesCoeffs
import Theorems.hex_cb.hex_ee.Thm_GlobalTheory_RowTest_ColField_coeff_mem_of_repr_mem
import Theorems.hex_c8.hex_91.Thm_GlobalTheory_RowTest_ColField_repr_mem_of_coeff_mem
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_91.hex_f9.Thm_GlobalTheory_Mem_ColAd_Sm_mulVec
import Theorems.hex_64.hex_79.Thm_GlobalTheory_Mem_R3_DatApi_sum_mem
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest Formalism.IndefR.WeilFull GlobalTheory.RowClaim
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RowTest GlobalTheory.RowTest.ColField
open MvPolynomial
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {ι : Type} [Fintype ι] {n : ℕ}
namespace GlobalTheory.RowTest.ColField
theorem _root_.solution {ι' : Type} [Fintype ι'] {n' : ℕ} (A : Subfield ℂ) (lam : ι → DomWeight n)
    (mu : ι' → DomWeight n') (f : VV ℂ lam →ₗ[ℂ] VV ℂ mu)
    (hf : ∀ a b, LinearMap.toMatrix (bVV ℂ lam) (bVV ℂ mu) f a b ∈ A) (v : VV ℂ lam)
    (hv : ∀ m, coeff m (v : Pol ℂ ι n) ∈ A) (m) : coeff m ((f v : VV ℂ mu) : Pol ℂ ι' n') ∈ A := by
  classical
  refine coeff_mem_of_repr_mem A mu (f v) (fun a => ?_) m
  rw [← LinearMap.toMatrix_mulVec_repr (bVV ℂ lam) (bVV ℂ mu) f v, Matrix.mulVec, dotProduct]
  exact sum_mem fun b _ => mul_mem (hf a b) (repr_mem_of_coeff_mem A lam v hv b)
end GlobalTheory.RowTest.ColField
