-- Prove2me | Theorems.hex_25.hex_ed.Thm_ReciprocityTheory_ChartRestriction_L1_Conv_sub
-- name    : ReciprocityTheory.ChartRestriction.L1.Conv.sub
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T15:36:38.206838+00:00
-- url     : https://prove2.me/theorems/25ed5169-d981-4c04-ae2d-f73b547dc901
-- title:
--   Conv: sub
-- statement:
--   The Conv construction uses the sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/UnramifiedIntegrals/ModEvalSer.lean#L50-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/UnramifiedIntegrals/ModEvalSer.lean#L50-L54

import Mathlib
import Definitions.hex_64.hex_f7.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModDefs
import Definitions.hex_56.hex_6d.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_CoeffRescaleExpandOfNotDvd
import Definitions.hex_33.hex_28.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModEvalSer
import Theorems.hex_8c.hex_23.Thm_ReciprocityTheory_ChartRestriction_L1_CoeffIn_sub
import Theorems.hex_d2.hex_9a.Thm_ReciprocityTheory_ChartRestriction_L1_IsMF_sub

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical UpperHalfPlane MatrixGroups CongruenceSubgroup Manifold
open ModularForm EisensteinSeries ModularFormClass UpperHalfPlane Formalism.L2.Th1.CM
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.L1

theorem ReciprocityTheory.ChartRestriction.L1.Conv.sub {f g : PowerSeries ℂ} (hf : Conv f) (hg : Conv g) : Conv (f - g) := by sorry
