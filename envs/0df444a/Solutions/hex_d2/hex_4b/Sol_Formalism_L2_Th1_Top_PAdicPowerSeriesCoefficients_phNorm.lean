-- Prove2me | solution 1 for Formalism.L2.Th1.Top.PAdicPowerSeriesCoefficients.phNorm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T19:46:35.19595+00:00
-- url     : https://prove2.me/submissions/10e843de-e3ed-436c-b113-a702f85a9d5c

import Definitions.hex_0c.hex_87.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthShapeOne
import Definitions.hex_d3.hex_7e.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_Joints
import Definitions.hex_25.hex_56.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_SecondLevelOfNormHolds
import Definitions.hex_0a.hex_2d.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_ComplexMultiplicationFieldData
import Definitions.hex_d5.hex_f5.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_BiextensionRelation
import Definitions.hex_8c.hex_94.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_FirstLevelFromUniversalLaw
import Definitions.hex_0b.hex_9b.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_OfClosedInt
import Theorems.hex_75.hex_59.Thm_Formalism_L2_Th1_Top_PAdicPowerSeriesCoefficients_map_mulBy
import Theorems.hex_63.hex_79.Thm_Formalism_L2_Th1_Top_PAdicPowerSeriesCoefficients_cc_mulBy
import Theorems.hex_9d.hex_69.Thm_Formalism_L2_Th1_Top_PAdicPowerSeriesCoefficients_lg_map
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_a5.hex_de.Thm_Formalism_L2_Th1_A_IsDer_map_sub
import Theorems.hex_03.hex_98.Thm_Formalism_L2_Th1_B_Map_map_psubst
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_ad.hex_72.Thm_Formalism_L2_Th1_C_JetSubstitutionLemmas_cc_mulBy
import Theorems.hex_d6.hex_e4.Thm_Formalism_L2_Th1_C_USideA_cc_mulBy
import Theorems.hex_e2.hex_a9.Thm_Formalism_L2_Th1_C_USideB_cc_mulBy
import Theorems.hex_c0.hex_25.Thm_Formalism_L2_Th1_D_BrC_phNorm_iff
import Theorems.hex_ff.hex_a7.Thm_Formalism_L2_Th1_D_CurveNormEndomorphisms_cc_mulBy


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
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.Top
open Formalism.L2.Th1.D
open Formalism.DworkPowerSeriesWeights (Integral)
open Formalism.InvariantFactorPaths.G7 (lgF at1 Simeq cob UnrOK IsLawOfLog)
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)
open Formalism.G (unitBall)
open Formalism.L2.Th1.Top.PAdicPowerSeriesCoefficients
variable {l : ℕ} [Fact l.Prime]
namespace Formalism.L2.Th1.Top.PAdicPowerSeriesCoefficients
theorem _root_.solution {σ : MaximalUnramifiedExtension l →+* MaximalUnramifiedExtension l} (hl : 2 ≤ l) {ph : PowerSeries (MaximalUnramifiedExtension l)} {α : MaximalUnramifiedExtension l}
    (h : NormRel l σ ph α) :
    Formalism.L2.Th1.C.PhNormAt (unitBall ℂ_[l]) (lgF ℂ_[l] l) (expF ℂ_[l] l)
      (PowerSeries.map (MaximalUnramifiedExtension l).subtype ph) (α : ℂ_[l]) ((σ α : MaximalUnramifiedExtension l) : ℂ_[l]) := by
  have h1 := lg_map ((BrC.phNorm_iff ph α).2 h)
  unfold Formalism.L2.Th1.C.PhNormAt Formalism.L2.Th1.C.Cong
  have e : MvPowerSeries.map (MaximalUnramifiedExtension l).subtype
      (PowerSeries.subst (Formalism.L2.Th1.C.mulBy (lgF (MaximalUnramifiedExtension l) l) (expF (MaximalUnramifiedExtension l) l) α) ph -
        (α * σ α) • ph) =
      PowerSeries.subst (Formalism.L2.Th1.C.mulBy (lgF ℂ_[l] l) (expF ℂ_[l] l) (α : ℂ_[l]))
        (PowerSeries.map (MaximalUnramifiedExtension l).subtype ph) -
        ((α : ℂ_[l]) * ((σ α : MaximalUnramifiedExtension l) : ℂ_[l])) • PowerSeries.map (MaximalUnramifiedExtension l).subtype ph := by
    rw [map_sub, Formalism.L2.Th1.B.Map.map_psubst (MaximalUnramifiedExtension l).subtype (cc_mulBy hl α),
      MvPowerSeries.smul_eq_C_mul, MvPowerSeries.smul_eq_C_mul, map_mul, MvPowerSeries.map_C]
    have h2 : MvPowerSeries.map (MaximalUnramifiedExtension l).subtype
        (Formalism.L2.Th1.C.mulBy (lgF (MaximalUnramifiedExtension l) l) (expF (MaximalUnramifiedExtension l) l) α) =
        Formalism.L2.Th1.C.mulBy (lgF ℂ_[l] l) (expF ℂ_[l] l) (α : ℂ_[l]) :=
      map_mulBy (MaximalUnramifiedExtension l).subtype hl α
    rw [h2, map_mul]
    rfl
  rw [← e]
  exact h1
end Formalism.L2.Th1.Top.PAdicPowerSeriesCoefficients
