-- Prove2me | Theorems.hex_2d.hex_8c.Thm_Formalism_MainNotions_S_continuous_coefOn_of
-- name    : Formalism.MainNotions.S.continuous_coefOn_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T20:40:27.396803+00:00
-- url     : https://prove2.me/theorems/2d8c8ae8-86d6-5b3a-91a3-8aedcf7c5545
-- title:
--   S: continuous coef On of
-- statement:
--   The S construction uses the continuous coef On of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/DvPosC.lean#L13-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/DvPosC.lean#L13-L17

import Mathlib
import Definitions.hex_51.hex_fa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_HidaSetting
import Definitions.hex_99.hex_26.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_DvPosC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
open Formalism Formalism.MainNotions Formalism.MainNotions.S
variable {n : ℕ} {ε : Fin n → Bool} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem Formalism.MainNotions.S.continuous_coefOn_of {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} (hU : IsURepOn (UJset ε) σ)
    (v w : H) : Continuous (coefOn (ε := ε) σ v w) := by sorry
