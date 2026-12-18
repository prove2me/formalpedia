-- Prove2me | Theorems.hex_0c.hex_82.Thm_UpperTheory_TNZ_Grp_P_KC_isOpen_inPow
-- name    : UpperTheory.TNZ.Grp.P_KC.isOpen_inPow
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T10:27:24.109533+00:00
-- url     : https://prove2.me/theorems/0c827ed7-f174-520d-898b-40a84bae3b78
-- title:
--   P KC: is Open in Pow
-- statement:
--   The P KC construction uses the is Open in Pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/InPowAlgebraMap.lean#L70-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/InPowAlgebraMap.lean#L70-L94

import Definitions.hex_99.hex_66.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_NonzeroLeviEigenvectorExists
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_7f.hex_18.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_InPowAlgebraMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel Matrix
open UpperTheory UpperTheory.TNZ UpperTheory.TNZ.Grp UpperTheory.TNZ.Grp.P_KC
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem UpperTheory.TNZ.Grp.P_KC.isOpen_inPow (r : ℕ) : IsOpen {x : k | InPow r x} := by sorry
