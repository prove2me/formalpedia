-- Prove2me | Theorems.hex_1e.hex_7a.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_sum_Icc_shift
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.sum_Icc_shift
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:26:55.990523+00:00
-- url     : https://prove2.me/theorems/1e7a6b2c-6e62-5cdd-9fc6-6e5ae36bcdeb
-- title:
--   Pf: sum Icc shift
-- statement:
--   The Pf construction uses the sum Icc shift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/LiftBoundOfIntegrality.lean#L12-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/LiftBoundOfIntegrality.lean#L12-L15

import Definitions.hex_2b.hex_54.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_YEPEComm
import Definitions.hex_f0.hex_b6.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_LiftBoundOfIntegrality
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

theorem Formalism.MainNotions.FormalGroupSystem.Pf.sum_Icc_shift (f : ℕ → ℝ) (m : ℕ) : ∑ j ∈ Icc 1 m, f j = ∑ j ∈ range m, f (j + 1) := by sorry
