-- Prove2me | Theorems.hex_19.hex_56.Thm_ReciprocityTheory_ChartRestriction_DS_S7_hs_eq_frobVG
-- name    : ReciprocityTheory.ChartRestriction.DS.S7.hs_eq_frobVG
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T01:01:37.890588+00:00
-- url     : https://prove2.me/theorems/1956bc1a-ad46-4a85-9d83-74faaa192941
-- title:
--   S7: hs eq frob VG
-- statement:
--   The S7 construction uses the hs eq frob VG property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/CasimirCoefficients/SignedIdentityColumns.lean#L278-L281
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/CasimirCoefficients/SignedIdentityColumns.lean#L278-L281

import Definitions.hex_4c.hex_7f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_IsClosedEmbeddingToM
import Definitions.hex_34.hex_4f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_SignedIdentityColumns
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory Matrix Topology Metric Kronecker
open scoped ENNReal NNReal
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
attribute [local instance] Matrix.frobeniusNormedAddCommGroup

theorem ReciprocityTheory.ChartRestriction.DS.S7.hs_eq_frobVG (A : Matrix (Fin n) (Fin n) ℂ) : hs A = ‖A‖ ^ 2 := by sorry
