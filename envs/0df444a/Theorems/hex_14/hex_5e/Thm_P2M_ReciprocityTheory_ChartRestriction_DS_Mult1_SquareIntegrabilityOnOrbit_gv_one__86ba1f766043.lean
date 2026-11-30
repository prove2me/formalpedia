-- Prove2me | Theorems.hex_14.hex_5e.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_Mult1_SquareIntegrabilityOnOrbit_gv_one__86ba1f766043
-- name    : P2M_ReciprocityTheory_ChartRestriction_DS_Mult1_SquareIntegrabilityOnOrbit_gv_one__86ba1f766043
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:40:55.178461+00:00
-- url     : https://prove2.me/theorems/145ea23a-dd25-5a73-9e8f-2159f1332131
-- title:
--   P2 M Reciprocity Theory Chart Restriction DS Mult1 Square Integrability On Orbit gv one  86ba1f766043: P2 M Reciprocity Theory Chart Restriction DS Mult1 Square Integrability On Orbit gv one  86ba1f76
-- statement:
--   The P2 M Reciprocity Theory Chart Restriction DS Mult1 Square Integrability On Orbit gv one  86ba1f766043 construction uses the P2 M Reciprocity Theory Chart Restriction DS Mult1 Square Integrability On Orbit gv one  86ba1f766043 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/ZeroOfOrbit.lean#L16-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/ZeroOfOrbit.lean#L16-L18

import Definitions.hex_e2.hex_a0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_WeightedL1OfL2
import Definitions.hex_08.hex_26.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_PhiIntegrable
import Definitions.hex_46.hex_f2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JSchurG
import Definitions.hex_7d.hex_61.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_ZeroOfOrbit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.SquareIntegrabilityOnOrbit
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2 ReciprocityTheory.ChartRestriction.DS.Mult1.BeEquiv ReciprocityTheory.ChartRestriction.DS.Mult1.Fold
variable {k r : ℕ} {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]

theorem P2M_ReciprocityTheory_ChartRestriction_DS_Mult1_SquareIntegrabilityOnOrbit_gv_one__86ba1f766043 : (1 : Mat k r) ∈ GV k r := by sorry

alias «ReciprocityTheory».«ChartRestriction».«DS».«Mult1».«SquareIntegrabilityOnOrbit».«gv_one'» := P2M_ReciprocityTheory_ChartRestriction_DS_Mult1_SquareIntegrabilityOnOrbit_gv_one__86ba1f766043
