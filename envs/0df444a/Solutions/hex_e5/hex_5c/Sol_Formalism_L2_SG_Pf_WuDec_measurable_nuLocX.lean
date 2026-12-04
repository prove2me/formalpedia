-- Prove2me | solution 1 for Formalism.L2.SG.Pf.WuDec.measurable_nuLocX
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T15:06:23.184145+00:00
-- url     : https://prove2.me/submissions/19bf9bad-8cc6-45b2-9aa4-0880f894889a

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
import Theorems.hex_2b.hex_dd.Thm_Formalism_L2_SG_Pf_WuDec_one_mem_Sloc
import Theorems.hex_18.hex_16.Thm_Formalism_L2_SG_Pf_WuDec_nuLocX_le
import Theorems.hex_bb.hex_68.Thm_Formalism_L2_SG_Pf_WuDec_continuous_opn_mul
import Theorems.hex_0a.hex_8c.Thm_P2M_Formalism_L2_SG_Pf_WuDec_continuous_opn_mul__fcec3f732e2a
import Theorems.hex_da.hex_e4.Thm_Formalism_L2_SG_WuDecayPf_opn_nonneg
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
theorem _root_.solution (v : InfinitePlace X.B.I.F) : Measurable (nuLocX X u v) := by
  obtain ⟨Dd, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense (Sloc X u v)
  have : Countable Dd := hDc.to_subtype
  have : Nonempty (Sloc X u v) := ⟨⟨1, one_mem_Sloc X u v⟩⟩
  have hne : Nonempty Dd := hDd.nonempty.to_subtype
  have heq : nuLocX X u v = fun x => ⨅ t : Dd, opn (uMat (((t : Sloc X u v) : Formalism.REAL.UJ (X.B.I.ε v)) * x)) := by
    funext x
    have hbd : BddBelow (Set.range fun t : Dd => opn (uMat (((t : Sloc X u v) : Formalism.REAL.UJ (X.B.I.ε v)) * x))) :=
      ⟨0, by rintro _ ⟨t, rfl⟩; exact opn_nonneg _⟩
    apply le_antisymm
    · exact le_ciInf fun t => nuLocX_le X u v x _ (t : Sloc X u v).2
    · refine le_ciInf fun t => ?_
      have hc : Continuous fun t : Sloc X u v => opn (uMat ((t : Formalism.REAL.UJ (X.B.I.ε v)) * x)) :=
        (continuous_opn_mul x).comp continuous_subtype_val
      have hcl : IsClosed {t : Sloc X u v | (⨅ s : Dd, opn (uMat (((s : Sloc X u v) : Formalism.REAL.UJ (X.B.I.ε v)) * x))) ≤
          opn (uMat ((t : Formalism.REAL.UJ (X.B.I.ε v)) * x))} := isClosed_le continuous_const hc
      have hsub : Dd ⊆ {t : Sloc X u v | (⨅ s : Dd, opn (uMat (((s : Sloc X u v) : Formalism.REAL.UJ (X.B.I.ε v)) * x))) ≤
          opn (uMat ((t : Formalism.REAL.UJ (X.B.I.ε v)) * x))} := fun t ht => ciInf_le hbd ⟨t, ht⟩
      have h2 := hcl.closure_subset_iff.2 hsub
      rw [hDd.closure_eq] at h2
      exact h2 (Set.mem_univ t)
  rw [heq]
  exact Measurable.iInf fun t => (continuous_opn_mul' _).measurable
end Formalism.L2.SG.Pf.WuDec
