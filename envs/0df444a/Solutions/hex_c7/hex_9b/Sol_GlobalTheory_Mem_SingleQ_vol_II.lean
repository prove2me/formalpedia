-- Prove2me | solution 1 for GlobalTheory.Mem.SingleQ.vol_II
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T12:41:57.597092+00:00
-- url     : https://prove2.me/submissions/94177a94-9cfb-460e-9f6c-36b0701d2745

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
import Theorems.hex_b8.hex_6a.Thm_GlobalTheory_Mem_SingleQ_isOpen_OP
import Theorems.hex_23.hex_14.Thm_GlobalTheory_Mem_SingleQ_finite_kF
import Theorems.hex_c0.hex_e0.Thm_Formalism_DoubleCosetMeasures_Final_volII
import Theorems.hex_34.hex_df.Thm_Formalism_DoubleCosetMeasures_P_volII
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_73.hex_16.Thm_GlobalTheory_T_card_residueRing_completion_chosenUniformiser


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
theorem _root_.solution (r t : ℕ) [MeasurableSpace (P.adicCompletion L)] [BorelSpace (P.adicCompletion L)]
    (ν₂ : Measure (Matrix (Fin t) (Fin r) (P.adicCompletion L))) [ν₂.IsAddLeftInvariant]
    (h2 : ν₂ (intMat (OP P) t r) = 1) :
    (ν₂ (IIset (OP P) ((piP P : (P.adicCompletion L)ˣ) : P.adicCompletion L))).toReal =
      (qP P : ℝ) ^ (-((t * r : ℕ) : ℤ)) := by
  have hq : (Nat.card (kF (OP P) _ (piP_mem P)) : ENNReal) = (qP P : ENNReal) := by
    rw [GlobalTheory.T.card_residueRing_completion_chosenUniformiser L P (piP_mem P)]
  have h := Formalism.DoubleCosetMeasures.Final.volII (P.adicCompletion L) (OP P) (isOpen_OP P) _ (piP_mem P) (Units.ne_zero _)
    (finite_kF P) t r ν₂
  rw [h2, hq] at h
  have e : ν₂ (IIset (OP P) ((piP P : (P.adicCompletion L)ˣ) : P.adicCompletion L)) = ((qP P : ENNReal) ^ (t * r))⁻¹ :=
    ENNReal.eq_inv_of_mul_eq_one_left h
  rw [e, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_natCast, _root_.zpow_neg, zpow_natCast]
end GlobalTheory.Mem.SingleQ
