-- Prove2me | Theorems.hex_40.hex_85.Thm_DiscreteGroups_sglob_LConvKM_isClosed_sesqSet
-- name    : DiscreteGroups.sglob.LConvKM.isClosed_sesqSet
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T17:44:47.961089+00:00
-- url     : https://prove2.me/theorems/4085f07d-4cb2-403c-82be-106b9ce4ec06
-- title:
--   LConv KM: is Closed sesq Set
-- statement:
--   The LConv KM construction uses the is Closed sesq Set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/LConvKMCore.lean#L146-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/LConvKMCore.lean#L146-L156

import Mathlib
import Definitions.hex_ac.hex_5e.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvKMCore
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set ComplexConjugate
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.LConvKM
variable {M : Type*} [AddCommGroup M] [Module ℂ M]

theorem DiscreteGroups.sglob.LConvKM.isClosed_sesqSet : IsClosed (sesqSet : Set (M → M → ℂ)) := by sorry
