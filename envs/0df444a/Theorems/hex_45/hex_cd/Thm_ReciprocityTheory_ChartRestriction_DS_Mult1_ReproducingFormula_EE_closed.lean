-- Prove2me | Theorems.hex_45.hex_cd.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_ReproducingFormula_EE_closed
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.ReproducingFormula.EE_closed
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T16:00:28.038183+00:00
-- url     : https://prove2.me/theorems/45cd2119-4cb5-58c0-bd5a-2345915d0410
-- title:
--   Reproducing Formula: EE closed
-- statement:
--   The Reproducing Formula construction uses the EE closed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JReproB.lean#L64-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JReproB.lean#L64-L67

import Definitions.hex_72.hex_e3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JReproA
import Definitions.hex_32.hex_1d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JReproB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory
open scoped ENNReal ComplexConjugate InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.ReproducingFormula
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2 ReciprocityTheory.ChartRestriction.DS.Mult1
variable {k r : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.ReproducingFormula.EE_closed (z : Fin (2 * r + k + 1) → ℂ) (hCG : IsClosedSubgroup (GV k r))
    (hCW : IsClosedSubgroup (UWset k r z)) (hCN : IsClosedSubgroup (Nset k r)) : IsClosed (EE k r z) := by sorry
