-- Prove2me | Theorems.hex_24.hex_ac.Thm_UpperTheory_TNZ_Grp_step_unif
-- name    : UpperTheory.TNZ.Grp.step_unif
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T10:17:58.752933+00:00
-- url     : https://prove2.me/theorems/24acea42-8922-5771-823e-9e7062952c21
-- title:
--   Grp: step unif
-- statement:
--   The Grp construction uses the step unif property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/Uniformizer₂.lean#L20-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/Uniformizer₂.lean#L20-L22

import Definitions.hex_99.hex_66.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_NonzeroLeviEigenvectorExists
import Definitions.hex_74.hex_70.Def_P2M_Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_Uniformizer__b26d8868feb98403
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel
open UpperTheory UpperTheory.TNZ UpperTheory.TNZ.Grp
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem UpperTheory.TNZ.Grp.step_unif : UniformizerProp (k := k) := by sorry
