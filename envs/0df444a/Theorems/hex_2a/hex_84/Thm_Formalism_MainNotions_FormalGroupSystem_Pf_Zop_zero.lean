-- Prove2me | Theorems.hex_2a.hex_84.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Zop_zero
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.Zop_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:21:48.915053+00:00
-- url     : https://prove2.me/theorems/2a847dd3-6a83-5f6a-8778-558331eef230
-- title:
--   Pf: Zop zero
-- statement:
--   The Pf construction uses the Zop zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/AofUpdate.lean#L41-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/AofUpdate.lean#L41-L43

import Definitions.hex_a6.hex_f0.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_RamifiedLatticeOfChainEstimates
import Definitions.hex_93.hex_a7.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_PrimeCastNeZero
import Definitions.hex_0b.hex_f9.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_AofUpdate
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
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
variable {p : ℕ} [Fact p.Prime] (X : Sys p)
variable {X}

theorem Formalism.MainNotions.FormalGroupSystem.Pf.Zop_zero (hL : LinD X) (v : X.Pl) (u m : ℕ → X.G.Kf) (j : ℕ) : X.Zop v u m j 0 = 0 := by sorry
