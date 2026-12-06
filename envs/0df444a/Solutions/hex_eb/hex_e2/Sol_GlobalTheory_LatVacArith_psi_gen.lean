-- Prove2me | solution 1 for GlobalTheory.LatVacArith.psi_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T18:44:18.308974+00:00
-- url     : https://prove2.me/submissions/7b649655-69d9-4bb4-89b5-aa0bffa85eed

import Mathlib
import Definitions.hex_3e.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsNotRelZero
import Definitions.hex_85.hex_ad.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_UnitaryConjugation
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_a3.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareTriple
import Definitions.hex_de.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareStanding
import Definitions.hex_1b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatAtVAtStable
import Definitions.hex_61.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_AddCharTrivialIntegralFiniteAdeleMul
import Definitions.hex_22.hex_fd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ProductFormulaHaar_TrSumOf
import Definitions.hex_60.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAddCharSymplecticLocalLatticeEqOne
import Theorems.hex_36.hex_89.Thm_GlobalTheory_LatVacArith_psi_int
import Theorems.hex_21.hex_7f.Thm_GlobalTheory_LatVacArith_symp_incM
import Theorems.hex_64.hex_a1.Thm_GlobalTheory_LatVacArith_trace_int_of_lat
import Theorems.hex_e8.hex_c8.Thm_GlobalTheory_LatVacArith_liftV_one_mul
import Theorems.hex_bc.hex_44.Thm_GlobalTheory_LatVacArith_eq_liftV_of_at
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_3a.hex_23.Thm_Formalism_DivisionValues_W5_blk
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_05.hex_db.Thm_GlobalTheory_AbLaw_SecOnR_smul_def
import Theorems.hex_1a.hex_71.Thm_GlobalTheory_LatVac_symp_smul_smul
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField MeasureTheory Matrix
open Classical
open scoped TensorProduct ComplexConjugate GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory.FunObj GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StdFrames Formalism.L2.DIV
open GlobalTheory.IndefiniteRowSideFullHecke.UnitaryConjugation (spV spW spW₁ spV₁ alpha beta Num skewGram blk conjU)
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model HasExp SplitsFully Chars)
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
noncomputable section
open GlobalTheory GlobalTheory.LatVacArith
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
variable {F : Type} [Field F] [NumberField F]
variable {E : Type} [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.LatVacArith
theorem _root_.solution (σ : E →ₐ[F] E) (B : Base F E) {n d r s r' s' : ℕ} (X : Spc F E n) (Y : Spc F E d)
    (hX : X.IsHerm σ B r s) (hY : Y.IsSkew σ B r' s') (hstd : IsStd B.ψ) (v : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Pl F) (θ : 𝓞 E) (b : AF F)
    (hb : GlobalTheory.AdelicU.evFin F v b ∈ v.adicCompletionIntegers F) {a a' : AF F}
    (ha : At (GlobalTheory.AdelicU.evFin F v) a) (hav : GlobalTheory.AdelicU.evFin F v a ∈ v.adicCompletionIntegers F)
    (hav' : GlobalTheory.AdelicU.evFin F v a' ∈ v.adicCompletionIntegers F)
    {x x' : Fin n → E} (hx : x ∈ X.L) (hx' : x' ∈ X.L) {y y' : Fin d → E} (hy : y ∈ Y.L) (hy' : y' ∈ Y.L) :
    B.ψ (b * GlobalTheory.WeilM.symp (R := AF F) (cA σ) (inclR (F := F) (AF F) (θ : E)) (incM F X.J) (incM F Y.J)
      (a • incM F (Matrix.vecMulVec x y)) (a' • incM F (Matrix.vecMulVec x' y'))) = 1 := by
  rw [GlobalTheory.LatVac.symp_smul_smul, symp_incM]
  set t := Algebra.trace F E ((θ : E) * (form σ X.J x x' * form σ Y.J y y')) with ht
  set c := b * a * a' with hc
  have hcv : GlobalTheory.AdelicU.evFin F v c ∈ v.adicCompletionIntegers F := by
    rw [hc, map_mul, map_mul]
    exact mul_mem (mul_mem hb hav) hav'
  have key : b * (a * a' * algebraMap F (AF F) t) =
      pairA F 0 (GlobalTheory.AdelicU.singleFin v (GlobalTheory.AdelicU.evFin F v c) * algebraMap F (Af F) t) := by
    have e1 : b * (a * a' * algebraMap F (AF F) t) = t • (GlobalTheory.LatVac.liftV v 1 * c) := by
      rw [Algebra.smul_def, hc]
      conv_lhs => rw [eq_liftV_of_at ha]
      ring
    rw [e1, liftV_one_mul, ← LinearMap.map_smul]
    show pairA F 0 (GlobalTheory.AdelicU.singleFin v (t • GlobalTheory.AdelicU.evFin F v c)) = _
    rw [LinearMap.map_smul, Algebra.smul_def, mul_comm]
  rw [key]
  refine psi_int hstd t (trace_int_of_lat σ B X Y hX hY θ hx hx' hy hy') _ fun w => ?_
  by_cases hw : w = v
  · subst hw
    rw [GlobalTheory.AdelicU.evalV_singleFin_self]
    exact hcv
  · rw [GlobalTheory.AdelicU.evalV_singleFin_ne hw]
    exact zero_mem _
end GlobalTheory.LatVacArith
