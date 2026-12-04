-- Prove2me | solution 1 for Formalism.L2.SG.Pf.WuDec.wuReprod_of_loc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T14:56:21.489388+00:00
-- url     : https://prove2.me/submissions/988f3128-acad-4034-9c7b-a5eb03ad5148

import Mathlib
import Definitions.hex_c0.hex_40.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_ConcreteSettingExists
import Definitions.hex_b7.hex_dd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_WuDecayPf
import Definitions.hex_67.hex_1d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SettingBlocks
import Definitions.hex_93.hex_c5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_GgExistsAddCharNeOne
import Definitions.hex_ec.hex_b6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ThresholdCubicInequalitySignPattern
import Definitions.hex_51.hex_40.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingHypothesesHoldFamily
import Definitions.hex_91.hex_56.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_NumericSettingWithGapSatisfiable
import Definitions.hex_9e.hex_65.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_TensInt
import Definitions.hex_74.hex_1b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHDef
import Definitions.hex_cc.hex_64.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_LocWSOf
import Definitions.hex_3c.hex_6c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_QuotRaw
import Definitions.hex_c0.hex_08.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LintegralFinProd
import Definitions.hex_ea.hex_21.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_WuDecayAll
import Theorems.hex_6c.hex_ba.Thm_Formalism_L2_SG_Pf_WuDec_integrable_and_integral_pi_apply
import Theorems.hex_74.hex_50.Thm_Formalism_L2_SG_Pf_WuDec_tens_smul
import Theorems.hex_8e.hex_00.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_Smooth2_congr
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.WuDecay
open scoped InnerProductSpace ENNReal NNReal
open Matrix
set_option linter.unusedVariables false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.WuDec
open Formalism.L2.SG.SplitPrimeNormLemmas Formalism.L2.SG.WuDecayPf
variable {D : D7} (X : HidaSetting D)
open Classical
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
namespace Formalism.L2.SG.Pf.WuDec
theorem _root_.solution {νl : ∀ v, Measure (Formalism.REAL.UJ (X.B.I.ε v))} (hL : LocDecayX X u νl) : WuReprod X u := by
  choose α Ω a hΩc h1 hαm hαs hαb hαr using fun v => (hL v).2
  refine ⟨fun z => ∏ v, α v (z v), Set.univ.pi Ω, ∏ v, (a v).toNNReal, isCompact_univ_pi hΩc,
    fun v _ => h1 v, Finset.measurable_prod _ fun v _ => (hαm v).comp (measurable_pi_apply v), ?_, ?_, ?_⟩
  · intro z hz v _
    exact hαs v (z v) ((Finset.prod_ne_zero_iff.1 hz) v (Finset.mem_univ v))
  · intro z
    rw [norm_prod, NNReal.coe_prod]
    exact Finset.prod_le_prod (fun v _ => norm_nonneg _)
      (fun v _ => (hαb v (z v)).trans (Real.le_coe_toNNReal _))
  · intro x
    have hT := integrable_and_integral_pi_apply (InfinitePlace X.B.I.F) (fun v => Formalism.REAL.UJ (X.B.I.ε v))
      (fun v => Formalism.REAL.muG (X.B.I.ε v)) (X.Vloc u) (X.Vpi u) (X.tensU u) (X.tensU_inner u) (X.tensU_span u)
      (fun v g => α v g • X.Wloc u v (x v * g)) (fun v => (hαr v (x v)).1)
    have heq : (fun z : X.B.I.Ginf => (∏ v, α v (z v)) • X.Wu u (x * z)) =
        fun z => X.tensU u (fun v => α v (z v) • X.Wloc u v (x v * z v)) := by
      funext z
      rw [tens_smul (X.tensU_inner u), X.Wu_tens]
      rfl
    refine ⟨?_, ?_⟩
    · rw [heq]; exact hT.1
    · rw [heq]
      show ∫ z, X.tensU u (fun v => α v (z v) • X.Wloc u v (x v * z v))
          ∂(Measure.pi fun v => Formalism.REAL.muG (X.B.I.ε v)) = X.Wu u x
      rw [hT.2, X.Wu_tens]
      congr 1
      funext v
      exact (hαr v (x v)).2
end Formalism.L2.SG.Pf.WuDec
