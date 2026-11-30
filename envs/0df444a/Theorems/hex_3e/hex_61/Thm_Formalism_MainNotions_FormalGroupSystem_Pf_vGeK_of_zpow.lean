-- Prove2me | Theorems.hex_3e.hex_61.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_vGeK_of_zpow
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.vGeK_of_zpow
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T07:23:47.539892+00:00
-- url     : https://prove2.me/theorems/3e619221-3dfe-4494-90bc-71cce954f972
-- title:
--   Pf: v Ge K of zpow
-- statement:
--   The Pf construction uses the v Ge K of zpow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/TheoremOfAlternateForm.lean#L56-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/TheoremOfAlternateForm.lean#L56-L63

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

theorem Formalism.MainNotions.FormalGroupSystem.Pf.vGeK_of_zpow (hfr : IsFractionRing X.G.O X.G.Kf) {x : X.G.Kf} {g : ℝ} {n : ℤ} (a : X.G.O)
    (hn : g * (X.eO : ℝ) ≤ n) (hx : x = piK X ^ n * algebraMap X.G.O X.G.Kf a) : X.vGeK x g := by sorry
