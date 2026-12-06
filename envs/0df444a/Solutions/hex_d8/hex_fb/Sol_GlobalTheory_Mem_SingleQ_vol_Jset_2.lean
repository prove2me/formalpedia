-- Prove2me | solution 2 for GlobalTheory.Mem.SingleQ.vol_Jset
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:41:51.55749+00:00
-- url     : https://prove2.me/submissions/38c6e9df-e6af-42fc-968d-96346e66828b

import Definitions.hex_f6.hex_19.Def_Formalism_LocalToGlobal_Divisibility_QLocTied
import Definitions.hex_03.hex_44.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_HostPins
import Definitions.hex_5f.hex_47.Def_Formalism_DoubleCosetMeasures_LatticeCoset
import Definitions.hex_e6.hex_a6.Def_Formalism_DoubleCosetMeasures_LowerUnipotentOrbits_IsClosedLowUni
import Definitions.hex_89.hex_59.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_TopoAF
import Definitions.hex_29.hex_29.Def_ReciprocityTheory_GeneralLinearIntegers_AlgebraMapIntMemOint
import Definitions.hex_60.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsNrm
import Definitions.hex_50.hex_86.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsLocalAtCompletionIntegersChosenUniformiserStatement
import Definitions.hex_33.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CardResidueRingCompletionChosenUniformiserStatement
import Definitions.hex_dc.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHaarGLCompletionIntegersVolOneStatement
import Definitions.hex_8c.hex_44.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAddHaarCompletionIntegralMatricesVolOneStatement
import Definitions.hex_7f.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CardGLFiniteFieldEqPowMulProdStatement
import Definitions.hex_41.hex_00.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SingleBlockDoublingIntegralValue
import Theorems.hex_d2.hex_fd.Thm_GlobalTheory_Mem_SingleQ_isMaximal_span
import Theorems.hex_b8.hex_6a.Thm_GlobalTheory_Mem_SingleQ_isOpen_OP
import Theorems.hex_d8.hex_fd.Thm_P2M_GlobalTheory_Mem_SingleQ_absNorm_ne_zero__d8776d6682fe
import Theorems.hex_23.hex_14.Thm_GlobalTheory_Mem_SingleQ_finite_kF
import Theorems.hex_ca.hex_cb.Thm_Formalism_DoubleCosetMeasures_Final_glRed
import Theorems.hex_66.hex_34.Thm_Formalism_DoubleCosetMeasures_Final_volJadd
import Theorems.hex_be.hex_c2.Thm_Formalism_DoubleCosetMeasures_P_glRed
import Theorems.hex_fc.hex_71.Thm_Formalism_DoubleCosetMeasures_P_volJadd
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_2b.hex_d4.Thm_GlobalTheory_EX_OB_Over_field
import Theorems.hex_bc.hex_70.Thm_GlobalTheory_EX_Pt_From_field
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_T_card_GL_finiteField_eq_pow_mul_prod
import Theorems.hex_73.hex_16.Thm_GlobalTheory_T_card_residueRing_completion_chosenUniformiser
import Theorems.hex_5f.hex_2a.Thm_GlobalTheory_T_isLocalAt_completionIntegers_chosenUniformiser


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix NumberField IsDedekindDomain Formalism.BasicNotions Formalism.DoubleCosetMeasures Formalism.L2.Host Formalism.L2.DIV Formalism.L2.DIV.QLoc GlobalTheory.Mem.HD
open scoped ComplexConjugate
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.SingleQ
variable {L : Type} [Field L] [NumberField L] (P : HeightOneSpectrum (𝓞 L))
namespace GlobalTheory.Mem.SingleQ
theorem _root_.solution (r : ℕ) [MeasurableSpace (P.adicCompletion L)] [BorelSpace (P.adicCompletion L)]
    (ν₁ : Measure (Matrix (Fin r) (Fin r) (P.adicCompletion L))) [ν₁.IsAddLeftInvariant]
    (h1 : ν₁ (intMat (OP P) r r) = 1) :
    (ν₁ (Jset (GLint (OP P) r))).toReal = Formalism.MainNotions.ZetaProductPairs.qE (qP P : ℝ) 1 r := by
  haveI := isMaximal_span (piP_mem P) (GlobalTheory.T.isLocalAt_completionIntegers_chosenUniformiser L P)
  letI : Field (kF (OP P) _ (piP_mem P)) := Ideal.Quotient.field _
  letI : Fintype (kF (OP P) _ (piP_mem P)) := @Fintype.ofFinite _ (finite_kF P)
  have hc : Nat.card (kF (OP P) _ (piP_mem P)) = qP P := GlobalTheory.T.card_residueRing_completion_chosenUniformiser L P (piP_mem P)
  have h := Formalism.DoubleCosetMeasures.Final.volJadd (P.adicCompletion L) (OP P) (isOpen_OP P) _ (piP_mem P) (Units.ne_zero _)
    (GlobalTheory.T.isLocalAt_completionIntegers_chosenUniformiser L P) (finite_kF P) r ν₁ (GLint (OP P) r) (fun g hg => hg.1) le_rfl
  rw [Formalism.DoubleCosetMeasures.Final.glRed (P.adicCompletion L) (OP P) _ (piP_mem P) (Units.ne_zero _) (GlobalTheory.T.isLocalAt_completionIntegers_chosenUniformiser L P)
    (finite_kF P) r, h1, mul_one, hc] at h
  have hG := GlobalTheory.T.card_GL_finiteField_eq_pow_mul_prod (kF (OP P) _ (piP_mem P)) r
  rw [Fintype.card_eq_nat_card, hc] at hG
  have h' := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast, ENNReal.toReal_natCast, hG] at h'
  have hq : (qP P : ℝ) ^ (r * r) ≠ 0 := pow_ne_zero _ (by exact_mod_cast absNorm_ne_zero₂ P)
  exact mul_right_cancel₀ hq (by rw [h', mul_comm])
end GlobalTheory.Mem.SingleQ
