-- Prove2me | Theorems.hex_2a.hex_91.Thm_Formalism_MainNotions_AuxBlock8_Pf_G5_fl_bounds
-- name    : Formalism.MainNotions.AuxBlock8.Pf.G5.fl_bounds
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T12:00:07.420491+00:00
-- url     : https://prove2.me/theorems/2a91a401-ad61-5ef7-ba1a-ce961c6f3aeb
-- title:
--   G5: fl bounds
-- statement:
--   The G5 construction uses the fl bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/PrimeRpowNegLevelLe.lean#L332-L356
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/PrimeRpowNegLevelLe.lean#L332-L356

import Definitions.hex_08.hex_1c.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_SummableAndTsumLeTwoMulDivOfLeDivPow
import Definitions.hex_59.hex_77.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_PrimeRpowNegLevelLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf Formalism.MainNotions.AuxBlock8.Pf.G5
variable {D : D7} {L : SizeData₂ D}

theorem Formalism.MainNotions.AuxBlock8.Pf.G5.fl_bounds (D : D7) (s : Scale) (C : ℝ) (hC : 0 ≤ C) (p : ℕ) (hp : p.Prime) :
    0 ≤ fl D s C p ∧ Real.log p * fl D s C p ≤ cfl D s C := by sorry
