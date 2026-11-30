-- Prove2me | Theorems.hex_1c.hex_dc.Thm_WlocSk_HM_wI_inj
-- name    : WlocSk.HM.wI_inj
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T22:41:08.486298+00:00
-- url     : https://prove2.me/theorems/1cdc926b-44c2-5575-83f5-35a863e8d3ac
-- title:
--   HM: w I inj
-- statement:
--   The HM construction uses the w I inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/LocalWeightCharts/NotMidCases.lean#L69-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/LocalWeightCharts/NotMidCases.lean#L69-L72

import Definitions.hex_a8.hex_12.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_InstLocallyCompactSpace
import Definitions.hex_4a.hex_56.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_NotMidCases
import Theorems.hex_b3.hex_5d.Thm_Formalism_FourierDecayAlt_P_B2x3_wI_inj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Topology
open scoped ComplexConjugate ENNReal NNReal
open WlocSk WlocSk.HM
open Formalism.QuantumDeterminants Formalism.MainNotions.S
variable {k r : ℕ}

theorem WlocSk.HM.wI_inj {a b : Fin (k + 1)} (h : wI k r a = wI k r b) : a = b := by sorry
