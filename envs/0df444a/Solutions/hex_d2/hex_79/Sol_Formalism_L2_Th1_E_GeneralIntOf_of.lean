-- Prove2me | solution 1 for Formalism.L2.Th1.E.GeneralIntOf_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T03:47:04.642051+00:00
-- url     : https://prove2.me/submissions/9cb855ac-bffc-4686-873c-eda15aa486e5

import Definitions.hex_43.hex_f0.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_StatementN
import Definitions.hex_c4.hex_42.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_ConstantCoeffInVarEqZero
import Definitions.hex_10.hex_69.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_PhNormFromDatum
import Definitions.hex_77.hex_e4.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_GeneralIntegrality
import Theorems.hex_92.hex_e7.Thm_Formalism_L2_Th1_E_GeneratorMatrix_tensor4_mul
import Theorems.hex_80.hex_07.Thm_Formalism_L2_Th1_E_GeneratorMatrix_cc_matCoord
import Theorems.hex_20.hex_4a.Thm_Formalism_L2_Th1_E_GeneratorMatrix_matCoord_comp
import Theorems.hex_a1.hex_14.Thm_Formalism_L2_Th1_E_GeneratorMatrix_matCoord_one
import Theorems.hex_b2.hex_25.Thm_Formalism_L2_Th1_E_GeneratorMatrix_tensor4_exp
import Theorems.hex_ef.hex_b1.Thm_Formalism_L2_Th1_C_Calc_cong_symm
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_0a.hex_45.Thm_Formalism_L2_Th1_C_IntegralMvPolynomialLemmas_intMv_mul
import Theorems.hex_a3.hex_d0.Thm_Formalism_L2_Th1_C_Pts_isPt_X
import Theorems.hex_90.hex_f8.Thm_Formalism_L2_Th1_C_Pts_isPt_flin
import Theorems.hex_2f.hex_31.Thm_Formalism_L2_Th1_C_mvExp_sub
import Theorems.hex_a1.hex_ce.Thm_Formalism_L2_Th1_E_CompatibleChartOperations_cc_phSum
import Theorems.hex_7f.hex_f6.Thm_Formalism_L2_Th1_E_CompatibleChartOperations_integral_iff
import Theorems.hex_8b.hex_13.Thm_Formalism_L2_Th1_E_CompatibleChartOperations_isPt_X
import Theorems.hex_5b.hex_72.Thm_Formalism_L2_Th1_E_CompatibleChartOperations_subst_phSum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.E
open Formalism.DworkPowerSeriesWeights (Integral mvExp)
open Formalism.InvariantFactorPaths.G7 (at1 Simeq)
open Formalism.L2.Th1.C (IntMv IntPS IsPt IsLogPair)
open CompatibleChartOperations
open GeneratorMatrix
namespace Formalism.L2.Th1.E
theorem _root_.solution (hF : FourthPower) (hU : Formalism.L2.Th1.C.UnitaryInv) (hP : ProdInt)
    (hS : SubstExpInt) (hC : CongIffSimeq) : GeneralIntOf := by
  intro K _ _ _ R hR l linv ph hFr O _ _ τ hEnd hBin hF1 hN hA n _ _ Θ γ hγ hK
  obtain ⟨κ, _, r, V, hr, hV, hEq⟩ := hK
  obtain ⟨hlp, hFG, hph⟩ := hFr
  have hγδ : γ * γ.conjTranspose = 1 := mul_eq_one_comm.1 hγ
  have hδ : γ.conjTranspose.conjTranspose * γ.conjTranspose = 1 := by
    rw [Matrix.conjTranspose_conjTranspose]
    exact hγδ
  have hpt : ∀ w, IsPt R (matCoord l linv τ γ.conjTranspose w) := fun w =>
    Formalism.L2.Th1.C.Pts.isPt_flin hlp hFG (fun _ => hEnd _) fun _ => isPt_X _
  obtain ⟨h1, h2⟩ := hP K κ (Fin 4 × n) ph r V hph hr hV
  obtain ⟨h3, h4, h5⟩ := hS K (Fin 4 × n) (Fin 4 × n) (matCoord l linv τ γ.conjTranspose)
    (fun i => (hpt i).1) (fun i => (integral_iff hR _).2 (hpt i).2) (phSum ph) (thetaProd r V)
    (cc_phSum hph) h2
  have hT : tensor4 Θ =
      mvExp (-(MvPowerSeries.subst (matCoord l linv τ γ.conjTranspose) (phSum ph))) *
        MvPowerSeries.subst (matCoord l linv τ γ.conjTranspose) (thetaProd r V) := by
    rw [← h3, ← h1, ← hEq, MvPowerSeries.subst_comp_subst_apply
      (MvPowerSeries.hasSubst_of_constantCoeff_zero (cc_matCoord hlp τ γ))
      (MvPowerSeries.hasSubst_of_constantCoeff_zero (cc_matCoord hlp τ γ.conjTranspose))]
    have hX : (fun w => MvPowerSeries.subst (matCoord l linv τ γ.conjTranspose)
        (matCoord l linv τ γ w)) = MvPowerSeries.X := by
      funext w
      rw [matCoord_comp hlp, hγδ, matCoord_one hlp]
    rw [hX, MvPowerSeries.subst_self]
    rfl
  have hcong : Formalism.L2.Th1.C.Cong R (phSum ph : MvPowerSeries (Fin 4 × n) K)
      (MvPowerSeries.subst (matCoord l linv τ γ.conjTranspose) (phSum ph)) := by
    rw [subst_phSum ph fun i => (hpt i).1]
    exact Formalism.L2.Th1.C.Calc.cong_symm (hU K R l linv ph ⟨hlp, hFG, hph⟩ O τ hEnd hBin hF1 hN hA
      (Fin 4 × n) γ.conjTranspose hδ (Fin 4 × n) MvPowerSeries.X fun _ => isPt_X _)
  have hsim := ((hC K R hR _ _ _).1 hcong).2
  apply hF
  rw [tensor4_mul, tensor4_exp hph, hT, ← mul_assoc]
  have hadd : mvExp (phSum ph : MvPowerSeries (Fin 4 × n) K) *
      mvExp (-(MvPowerSeries.subst (matCoord l linv τ γ.conjTranspose) (phSum ph))) =
      mvExp ((phSum ph : MvPowerSeries (Fin 4 × n) K) -
        MvPowerSeries.subst (matCoord l linv τ γ.conjTranspose) (phSum ph)) :=
    (Formalism.L2.Th1.C.mvExp_sub (cc_phSum hph) h5).symm
  rw [hadd]
  exact (integral_iff hR _).2 (Formalism.L2.Th1.C.IntegralMvPolynomialLemmas.intMv_mul ((integral_iff hR _).1 hsim)
    ((integral_iff hR _).1 h4))
end Formalism.L2.Th1.E
