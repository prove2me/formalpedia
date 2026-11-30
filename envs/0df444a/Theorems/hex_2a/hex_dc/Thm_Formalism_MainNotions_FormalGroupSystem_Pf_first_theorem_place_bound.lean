-- Prove2me | Theorems.hex_2a.hex_dc.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_first_theorem_place_bound
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.first_theorem_place_bound
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T22:26:02.888468+00:00
-- url     : https://prove2.me/theorems/2adceddb-30c4-5fe6-9f78-8b1829a89318
-- title:
--   Pf: first theorem place bound
-- statement:
--   The Pf construction uses the first theorem place bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/FirstTheoremPlaceBound.lean#L20-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/FirstTheoremPlaceBound.lean#L20-L22

import Definitions.hex_11.hex_17.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_EaApplyDScale
import Definitions.hex_22.hex_70.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_NmRestNormOfPlace
import Definitions.hex_89.hex_9a.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_ThRestGcVOf
import Definitions.hex_bb.hex_3f.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_BiadditiveSecondVariable
import Definitions.hex_63.hex_07.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_FirstTheoremPlaceBound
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
variable {p : ℕ} [hp : Fact p.Prime] (X : Sys p) (Y : Pend X)

theorem Formalism.MainNotions.FormalGroupSystem.Pf.first_theorem_place_bound (D : Formalism.BasicNotions.D7) (hG : RestGc p) (hJ : ea_BrJet X) : EntryBoundOfHypotheses X Y D := by sorry
