-- Prove2me | Theorems.hex_01.hex_2d.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Cnt_range_psi
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.Cnt.range_psi
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T13:44:26.946724+00:00
-- url     : https://prove2.me/theorems/012d1679-9d31-5983-82af-b86dcd2c86c5
-- title:
--   Cnt: range psi
-- statement:
--   The Cnt construction uses the range psi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/IsLatticeBetween.lean#L65-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/IsLatticeBetween.lean#L65-L70

import Definitions.hex_90.hex_8c.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_CountLoc
import Definitions.hex_3f.hex_e3.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_IsLatticeBetween
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf Formalism.MainNotions.FormalGroupSystem.Pf.Cnt
open Formalism.MainNotions.G
variable {W Qq : Type} [CommRing W] [Field Qq] [Algebra W Qq] {n : ℕ}

theorem Formalism.MainNotions.FormalGroupSystem.Pf.Cnt.range_psi (g : Matrix (Fin n) (Fin n) Qq) : LinearMap.range (psi (W := W) g) = colSpan W g := by sorry
