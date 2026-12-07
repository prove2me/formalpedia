-- Prove2me | solution 1 for GlobalTheory.WtClass.isUPt_ptOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:58:38.135725+00:00
-- url     : https://prove2.me/submissions/3ccb3b24-dd81-45cf-93f0-980a48be03e9

import Mathlib
import Definitions.hex_77.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AlgWeightHighestWeightExistsUniqueAntitoneStatement
import Definitions.hex_23.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AlgebraicWeightPolyMatrixMultiplicativeStatement
import Definitions.hex_12.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPolynomialRepGLComplexAlgebraicWeightEvalPointStatement
import Definitions.hex_b5.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsBorelEigenvectorOfPolynomialRepGLComplexStatement
import Definitions.hex_8d.hex_19.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpanRationalPointOrbitAlgebraicWeight
import Definitions.hex_54.hex_e3.Def_Formalism_LocalToGlobal_Columns_MtAdWtIrr
import Definitions.hex_f9.hex_7f.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_HwFixEx
import Definitions.hex_41.hex_c9.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_HwFixLine
import Definitions.hex_7e.hex_cc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightConjugacy_GLDense
import Definitions.hex_38.hex_00.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnivChar
import Definitions.hex_86.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NoFormsOff
import Definitions.hex_80.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SubsetTwistExceptionalPlaces
import Definitions.hex_92.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrameEquivApply
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_86.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MulVecEqProdSmul
import Definitions.hex_4a.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgebraicWeightDominantIsoExists
import Theorems.hex_41.hex_23.Thm_GlobalTheory_WtClass_ptOf_emb
import Theorems.hex_3b.hex_7b.Thm_GlobalTheory_WtClass_ptOf_conj
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_f5.hex_7f.Thm_Formalism_HC_HostRaw_conj_conj
import Theorems.hex_d4.hex_ce.Thm_Formalism_L2_Pj_conj_conj
import Theorems.hex_f2.hex_35.Thm_Formalism_MainNotions_ExistsIdealDenominator_conj_conj
import Theorems.hex_2e.hex_c4.Thm_Formalism_MainNotions_LatticeVariant_conj_conj
import Theorems.hex_c4.hex_9d.Thm_Formalism_MainNotions_UnusedSlot33_HK_conj_conj
import Theorems.hex_70.hex_cc.Thm_GlobalTheory_AlgWtHW_conj_conj
import Theorems.hex_8a.hex_34.Thm_GlobalTheory_GalChar_conj_conj
import Theorems.hex_90.hex_8b.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnitaryHeckeCharacterIdele_conj_conj
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
import Theorems.hex_13.hex_f1.Thm_GlobalTheory_Mem_EtaExt_conj_conj
import Theorems.hex_ab.hex_b5.Thm_GlobalTheory_QNorm_IsQuad_conj_conj
import Theorems.hex_67.hex_8c.Thm_GlobalTheory_ZH_RatModel_val_mul
import Theorems.hex_38.hex_4a.Thm_GlobalTheory_ZH_RatModel_val_one
import Theorems.hex_f4.hex_36.Thm_PI_UnitaryGroupMassFormula_HwConjInf_conj_conj
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.LFun.val_mul
attribute [local simp] GlobalTheory.LFun.val_one



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.WtClass
open Matrix Formalism.L2.NG ReciprocityTheory.Aut Formalism.AUTREP NumberField GlobalTheory.AlgWtHW Filter Topology
open Formalism.L2.Col
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  (emb : ι → L →+* ℂ) (hinj : Function.Injective emb)
  (hcm : ∀ τ τ', emb τ ≠ ComplexEmbedding.conjugate (emb τ'))
  (hall : ∀ σ : L →+* ℂ, ∃ t, σ = emb t ∨ σ = ComplexEmbedding.conjugate (emb t))
include hinj hcm
include hall
namespace GlobalTheory.WtClass
theorem _root_.solution (g : ι → GL (Fin n) ℂ) : IsUPt (ptOf emb g) := by
  intro σ
  obtain ⟨t, rfl | rfl⟩ := hall σ
  · rw [ptOf_emb emb hinj hcm, ptOf_conj emb hinj hcm, Matrix.transpose_transpose, ← Units.val_mul, mul_inv_cancel,
      Units.val_one]
  · rw [conj_conj, ptOf_emb emb hinj hcm, ptOf_conj emb hinj hcm, ← Matrix.transpose_mul, ← Units.val_mul, mul_inv_cancel,
      Units.val_one, Matrix.transpose_one]
end GlobalTheory.WtClass
