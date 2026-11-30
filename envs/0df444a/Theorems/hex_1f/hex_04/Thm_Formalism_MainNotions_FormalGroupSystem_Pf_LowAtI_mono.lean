-- Prove2me | Theorems.hex_1f.hex_04.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_LowAtI_mono
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.LowAtI.mono
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T10:31:25.705382+00:00
-- url     : https://prove2.me/theorems/1f040270-e00f-426c-af8a-008efb6e19d0
-- title:
--   Low At I: mono
-- statement:
--   The Low At I construction uses the mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/AuxUOfFirstTheoremPlaceBound.lean#L44-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/AuxUOfFirstTheoremPlaceBound.lean#L44-L46

import Definitions.hex_a6.hex_f0.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_RamifiedLatticeOfChainEstimates
import Definitions.hex_51.hex_6c.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_AuxUOfFirstTheoremPlaceBound
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_d9.hex_97.Thm_Formalism_MainNotions_FormalGroupSystem_Pend_LowAt_mono
import Theorems.hex_d8.hex_a0.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_EntB_mono
import Theorems.hex_a3.hex_5a.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_PlaceB_mono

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
variable {p : ℕ} [Fact p.Prime] (X : Sys p) (Y : Pend X)
variable {X Y}

theorem Formalism.MainNotions.FormalGroupSystem.Pf.LowAtI.mono {j : ℕ} {v : X.Pl} {i : ℕ} {g g' : ℝ} (h : g' ≤ g) (hg : LowAtI X Y j v i g) :
    LowAtI X Y j v i g' := by sorry
