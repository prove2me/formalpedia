-- Prove2me | solution 1 for Formalism.L2.SG.Pf.BunEx.ds_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T16:00:45.07068+00:00
-- url     : https://prove2.me/submissions/be3a6ce7-dfcb-4011-bb7a-452fb74ccbb9

import Mathlib
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_17.hex_c8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_RightRegularIsometricMultiplicative
import Definitions.hex_aa.hex_c6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_RrdStronglyMeasurable
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Definitions.hex_2b.hex_f7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_ProjRows
import Definitions.hex_29.hex_ab.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnimodularity_ConstructionA
import Definitions.hex_a2.hex_57.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnimodularity_ConstructionB
import Definitions.hex_e1.hex_d8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnimodularity_ConstructionD
import Definitions.hex_82.hex_99.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_AdIndexEq
import Definitions.hex_1c.hex_46.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeLitG
import Definitions.hex_45.hex_c4.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_UnitaryPointsRankZeroSubsingleton
import Definitions.hex_67.hex_1d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SettingBlocks
import Definitions.hex_b7.hex_dd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_WuDecayPf
import Definitions.hex_e7.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LevelSubgroupCharacterUnitary
import Definitions.hex_1d.hex_9b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_BunExists
import Theorems.hex_66.hex_bd.Thm_Formalism_L2_SG_Pf_BunD_gap_lamS
import Theorems.hex_85.hex_0e.Thm_Formalism_L2_SG_Pf_BunD_hc_cast
import Theorems.hex_c4.hex_bf.Thm_Formalism_L2_SG_Pf_BunD_gap_cast
import Theorems.hex_2e.hex_ef.Thm_Formalism_MainNotions_GapDS_thrE_le
import Theorems.hex_97.hex_85.Thm_Formalism_MainNotions_S_Inh_aut_isHCParam_lamS
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.SplitPrimeNormLemmas
open scoped InnerProductSpace Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.BunEx
variable {D : D7}
namespace Formalism.L2.SG.Pf.BunEx
theorem _root_.solution (hDS : Formalism.MainNotions.DiscreteSeriesWeylDimension.DiscreteSeriesExistsG) (hG : Formalism.L2.SG.ConcreteSettingExists.GapHyp D)
    (A : UnitaryGroupInstance D) (v : InfinitePlace A.I.F) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (σ : Matrix (Fin A.I.n) (Fin A.I.n) ℂ → (H →L[ℂ] H)), IsDS (A.I.ε v) (lamOf A v) σ := by
  have hε : A.I.ε v = fun i => epsS D.R (Fin.cast A.n_eq i) := funext (A.eps_eq v)
  have hp : Formalism.QuantumDeterminants.IsHCParam (lamOf A v) :=
    BunD.hc_cast A.n_eq (Formalism.MainNotions.S.Inh.aut_isHCParam_lamS D.R (D.hc (A.pl v)))
  have hgap : Formalism.QuantumDeterminants.GapAtLeast (A.I.ε v) (lamOf A v) (((16 * (D.R.r : ℚ) ^ 19 : ℚ)) : ℝ) := by
    rw [hε]
    exact BunD.gap_cast A.n_eq (BunD.gap_lamS D.R (D.hc (A.pl v)) (by positivity)
      (fun j hj => hG.2 (A.pl v) j hj))
  have hr : (1801 : ℝ) ≤ (D.R.r : ℝ) := by exact_mod_cast hG.1
  have hthr : Formalism.MainNotions.GapDS.thrE (A.I.ε v) < (((16 * (D.R.r : ℚ) ^ 19 : ℚ)) : ℝ) := by
    have hn5 : (5 : ℝ) ≤ (A.I.n : ℝ) := by rw [A.n_eq]; linarith
    refine lt_of_le_of_lt (Formalism.MainNotions.GapDS.thrE_le _ hn5) ?_
    rw [A.n_eq]
    push_cast
    set R : ℝ := (D.R.r : ℝ)
    have h1 : (1 : ℝ) ≤ R ^ 16 := one_le_pow₀ (by linarith)
    have h2 : 0 < R ^ 3 := by positivity
    have e : R ^ 19 = R ^ 3 * R ^ 16 := by ring
    rw [e]; nlinarith
  exact hDS _ _ _ hp _ hgap hthr
end Formalism.L2.SG.Pf.BunEx
