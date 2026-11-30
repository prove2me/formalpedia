-- Prove2me | Theorems.hex_23.hex_94.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_natInv_mem
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.natInv_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:24:36.232484+00:00
-- url     : https://prove2.me/theorems/2394dfcb-a8cd-55ba-9549-200c598639eb
-- title:
--   Pf: nat Inv mem
-- statement:
--   The Pf construction uses the nat Inv mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/InLatCSmulC.lean#L87-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/InLatCSmulC.lean#L87-L103

import Definitions.hex_cb.hex_a1.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_ValuationBoundAdd
import Definitions.hex_d7.hex_7e.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_InLatCSmulC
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
variable {p : ℕ} [Fact p.Prime] {X : Sys p} (Y : Pend X)

theorem Formalism.MainNotions.FormalGroupSystem.Pf.natInv_mem (m : ℕ) (hm : ¬ p ∣ m) : ((m : Y.Kc))⁻¹ ∈ Y.Oc := by sorry
