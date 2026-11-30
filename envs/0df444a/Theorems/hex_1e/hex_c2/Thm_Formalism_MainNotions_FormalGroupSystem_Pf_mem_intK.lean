-- Prove2me | Theorems.hex_1e.hex_c2.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_mem_intK
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.mem_intK
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T07:07:17.168921+00:00
-- url     : https://prove2.me/theorems/1ec292b4-9d56-55ff-a8f5-7170eac405d3
-- title:
--   Pf: mem int K
-- statement:
--   The Pf construction uses the mem int K property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/TheoremOfAlternateForm.lean#L41-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/TheoremOfAlternateForm.lean#L41-L43

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_34.hex_8e.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_TheoremOfAlternateForm
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
variable {p : ℕ} [Fact p.Prime] (X : Sys p)

theorem Formalism.MainNotions.FormalGroupSystem.Pf.mem_intK {x : X.G.Kf} : x ∈ X.intK ↔ ∃ a : X.G.O, algebraMap X.G.O X.G.Kf a = x := by sorry
