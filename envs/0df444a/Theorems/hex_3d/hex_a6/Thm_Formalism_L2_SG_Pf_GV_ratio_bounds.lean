-- Prove2me | Theorems.hex_3d.hex_a6.Thm_Formalism_L2_SG_Pf_GV_ratio_bounds
-- name    : Formalism.L2.SG.Pf.GV.ratio_bounds
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-30T15:28:08.178271+00:00
-- url     : https://prove2.me/theorems/3da6d78b-5f8b-5b72-abe0-518937597175
-- title:
--   GV: ratio bounds
-- statement:
--   The GV construction uses the ratio bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/JacConstGVol.lean#L367-L438
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/JacConstGVol.lean#L367-L438

import Mathlib
import Definitions.hex_2b.hex_43.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SGauge
import Definitions.hex_9a.hex_4f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstBHModel
import Definitions.hex_9e.hex_16.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstBHVolP
import Definitions.hex_9f.hex_07.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_VolUDensity
import Definitions.hex_8a.hex_f3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_UnGrpHaarProbExists
import Definitions.hex_a6.hex_98.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_BridgeA
import Definitions.hex_30.hex_36.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstGVol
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
open Formalism.MainNotions.S ReciprocityTheory.ChartRestriction.DS Formalism.L2.SG.Pf.BH.Model
variable {k : ℕ}

theorem Formalism.L2.SG.Pf.GV.ratio_bounds {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ ρ : ℝ, 0 < ρ → ρ < δ →
      (Formalism.REAL.muG (εT k) Set.univ).toReal * (1 - η) / (ReciprocityTheory.ChartRestriction.DS.volU k * 2 ^ Fintype.card (Low k)) ≤
                Gauge.ratioAt (εT k) ρ ∧
        Gauge.ratioAt (εT k) ρ ≤
          (Formalism.REAL.muG (εT k) Set.univ).toReal * (1 + η) / (ReciprocityTheory.ChartRestriction.DS.volU k * 2 ^ Fintype.card (Low k)) := by sorry
