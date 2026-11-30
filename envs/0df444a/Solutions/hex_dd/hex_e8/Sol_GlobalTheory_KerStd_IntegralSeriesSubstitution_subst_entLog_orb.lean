-- Prove2me | solution 1 for GlobalTheory.KerStd.IntegralSeriesSubstitution.subst_entLog_orb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:53:55.825313+00:00
-- url     : https://prove2.me/submissions/bca3d6ac-ae41-42c4-bdb0-f3314d662a64

import Mathlib
import Definitions.hex_ec.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_StdBases
import Definitions.hex_82.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_BeData
import Definitions.hex_ee.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ExistsConstantCoeffOne
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_91.hex_e7.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_KappaIntegralOfCalculation
import Definitions.hex_0b.hex_9b.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_OfClosedInt
import Definitions.hex_49.hex_60.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_BiextensionHypothesesOfLevelOne
import Definitions.hex_78.hex_6d.Def_Formalism_GaussJetBounds_GaussJetProofs_LogarithmWeightComparison
import Definitions.hex_52.hex_e2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitPowerSeriesCoefficients_OrbEmb
import Definitions.hex_86.hex_84.Def_Formalism_GaussJetBounds_GaussJetProofs_OrbMul
import Definitions.hex_5e.hex_27.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitJetDegreeBound_JetTdegEqDegree
import Definitions.hex_10.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIntegralOrbitSeries
import Definitions.hex_06.hex_28.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_StandardSeriesBConditionsLargePrime
import Definitions.hex_cd.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HyperbolicPairAdditiveCoordsLinearFormsStatement
import Definitions.hex_a0.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExpFactorAllOrbitsEqProdOrbitsStatement
import Definitions.hex_a1.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_OrbitIdentityAllOfIntegralClassHostLog
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_a5.hex_09.Thm_Formalism_L2_Th1_F_EndoZ_T_congr
import Theorems.hex_fc.hex_9e.Thm_Formalism_L2_Th1_F_Universal_IsU_congr
import Theorems.hex_e9.hex_13.Thm_Formalism_MainNotions_DIV_Bridge_OneLetterJetKernel_jetLogG_eq_entLog
import Theorems.hex_39.hex_a6.Thm_GlobalTheory_KerStd_CofactorConverse_entLog_eq_letLog
import Theorems.hex_f9.hex_d4.Thm_PI_OrbJet_AU_rename_jet


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.TaylorLogMetric GlobalTheory.KerStd Classical
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)
open Formalism.L2.Th1.D (F1 F2 OwOK TrDual phFF)
open Formalism.InvariantFactorPaths.G7 (UnrOK IsLawOfLog cob)
open GlobalTheory GlobalTheory.KerStd
open GlobalTheory.KerStd.IntegralSeriesSubstitution
open MvPowerSeries
open Formalism.DworkPowerSeriesWeights (Integral mvExp entLog ZV)
namespace GlobalTheory.KerStd.IntegralSeriesSubstitution
theorem _root_.solution (D : D7) (p : ℕ) [Fact p.Prime] {M N N' : ℕ} (κ : Fin M → OrbitPlaces.Pl D × Fin N)
    (y : ZV (nP D p) M N') :
    subst (fun y' : ZV (nP D p) M N' =>
        (X (OrbitPlaces.orbMap D p (κ y'.2.1).1 y'.1, (κ y'.2.1).2, y'.2.2) : MvPowerSeries (OrbitPlaces.Pl D × Fin N × Fin N') ℂ_[p]))
      (entLog (K := ℂ_[p]) p y) = OrbitPlaces.logPl D p (OrbitPlaces.orbMap D p (κ y.2.1).1 y.1, (κ y.2.1).2, y.2.2) := by
  obtain ⟨s, a', b⟩ := y
  have hY : HasSubst (fun s' : ZMod (nP D p) => (X (s', a', b) : MvPowerSeries (ZV (nP D p) M N') ℂ_[p])) :=
    hasSubst_of_constantCoeff_zero fun _ => constantCoeff_X _
  have hπ : HasSubst (fun y' : ZV (nP D p) M N' =>
        (X (OrbitPlaces.orbMap D p (κ y'.2.1).1 y'.1, (κ y'.2.1).2, y'.2.2) : MvPowerSeries (OrbitPlaces.Pl D × Fin N × Fin N') ℂ_[p])) :=
    hasSubst_of_constantCoeff_zero fun _ => constantCoeff_X _
  have hY2 : HasSubst (fun s' : ZMod (nP D p) => (X (s', (κ a').2, b) : MvPowerSeries (ZV (nP D p) N N') ℂ_[p])) :=
    hasSubst_of_constantCoeff_zero fun _ => constantCoeff_X _
  have hP : HasSubst (X ∘ ⇑(PI.OrbJet.AU.pE D p (κ a').1 (Fin N × Fin N')) :
      ZMod (nP D p) × Fin N × Fin N' → MvPowerSeries (OrbitPlaces.Pl D × Fin N × Fin N') ℂ_[p]) :=
    hasSubst_of_constantCoeff_zero fun _ => constantCoeff_X _
  have hE := PI.OrbJet.AU.rename_jet D p (β := Fin N × Fin N') (κ a').1 (s, (κ a').2, b)
  rw [Formalism.MainNotions.DIV.Bridge.OneLetterJetKernel.jetLogG_eq_entLog p (nP D p) N N' (s, (κ a').2, b),
    GlobalTheory.KerStd.CofactorConverse.entLog_eq_letLog, MvPowerSeries.rename_eq_subst,
    subst_comp_subst_apply hY2 hP] at hE
  show _ = PI.OrbJet.logPl D p (PI.OrbJet.AU.pE D p (κ a').1 (Fin N × Fin N') (s, (κ a').2, b))
  rw [← hE, GlobalTheory.KerStd.CofactorConverse.entLog_eq_letLog, subst_comp_subst_apply hY hπ]
  congr 1
  funext s'
  rw [subst_X hπ, subst_X hP]
  rfl
end GlobalTheory.KerStd.IntegralSeriesSubstitution
