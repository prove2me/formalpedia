-- Prove2me | solution 1 for Formalism.L2.SG.Pf.GV.gaugeVolU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-30T15:51:06.856865+00:00
-- url     : https://prove2.me/submissions/0c39d854-ccb3-4a3c-8e26-f6446db8cac2

import Mathlib
import Definitions.hex_2b.hex_43.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SGauge
import Definitions.hex_9a.hex_4f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstBHModel
import Definitions.hex_9e.hex_16.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstBHVolP
import Definitions.hex_9f.hex_07.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_VolUDensity
import Definitions.hex_8a.hex_f3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_UnGrpHaarProbExists
import Definitions.hex_a6.hex_98.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_BridgeA
import Definitions.hex_30.hex_36.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstGVol
import Theorems.hex_b4.hex_c6.Thm_Formalism_L2_SG_Pf_GV_volU_ratio
import Theorems.hex_ac.hex_81.Thm_Formalism_L2_SG_Pf_GV_ratio_tendsto
import Theorems.hex_28.hex_7e.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_congr
import Theorems.hex_cb.hex_55.Thm_Formalism_MainNotions_LevelRaisingOperators_CommF_congr
import Theorems.hex_33.hex_83.Thm_Formalism_MainNotions_LevelRaisingOperators_IsMul_congr
import Theorems.hex_f3.hex_33.Thm_Formalism_MainNotions_S_Gauge_gaugeU_eq
import Theorems.hex_76.hex_02.Thm_P2M_Formalism_MainNotions_BridgeLemma__frSR_congr_0d15b37ffd01
import Theorems.hex_7b.hex_3f.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_volU_pos__f5a26345d983
import Theorems.hex_4d.hex_1b.Thm_ReciprocityTheory_ChartRestriction_DS_volU_ratio


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open MeasureTheory Filter Topology Matrix
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.GV
open Formalism.MainNotions.S ReciprocityTheory.ChartRestriction.DS
variable {k : ℕ}
namespace Formalism.L2.SG.Pf.GV
theorem _root_.solution (k : ℕ) :
    Gauge.GaugeDens (εT k) ∧ Gauge.muGauge (εT k) Set.univ = ENNReal.ofReal (Formalism.MainNotions.S.UnitaryVolumeMass.volU k) := by
  have hT := ratio_tendsto k
  have hg := Gauge.gaugeU_eq hT
  set Z := (Formalism.REAL.muG (εT k) Set.univ).toReal with hZ
  set D := ReciprocityTheory.ChartRestriction.DS.volU k * 2 ^ Fintype.card (Low k) with hD
  have hDp : 0 < D := mul_pos (ReciprocityTheory.ChartRestriction.DS.volU_pos' k) (by positivity)
  have h0 : Formalism.REAL.muG (εT k) Set.univ ≠ 0 := (isOpen_univ.measure_pos _ Set.univ_nonempty).ne'
  have hfin : Formalism.REAL.muG (εT k) Set.univ ≠ ⊤ := measure_ne_top _ _
  have hZp : 0 < Z := ENNReal.toReal_pos h0 hfin
  refine ⟨⟨by rw [hg]; exact hT, by rw [hg]; exact div_pos hZp hDp⟩, ?_⟩
  unfold Gauge.muGauge
  rw [Measure.smul_apply, smul_eq_mul, hg, ← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_mul (by positivity),
    volU_ratio]
  congr 1
  rw [← hZ]
  field_simp
  ring
end Formalism.L2.SG.Pf.GV
