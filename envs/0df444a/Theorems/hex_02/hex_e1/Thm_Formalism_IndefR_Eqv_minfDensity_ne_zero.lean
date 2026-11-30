-- Prove2me | Theorems.hex_02.hex_e1.Thm_Formalism_IndefR_Eqv_minfDensity_ne_zero
-- name    : Formalism.IndefR.Eqv.minfDensity_ne_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T12:47:16.307653+00:00
-- url     : https://prove2.me/theorems/02e1781e-f06c-5f91-bd95-27014255e0f0
-- title:
--   Eqv: minf Density ne zero
-- statement:
--   The Eqv construction uses the minf Density ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/MinfLev.lean#L10-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/MinfLev.lean#L10-L12

import Definitions.hex_a7.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_BaseSt
import Definitions.hex_53.hex_31.Def_Formalism_LocalToGlobal_IndefiniteReal_HaarTransfer_MinfUnique
import Definitions.hex_fe.hex_20.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_MinfLev
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions MeasureTheory
open Formalism Formalism.IndefR Formalism.IndefR.Eqv

theorem Formalism.IndefR.Eqv.minfDensity_ne_zero (N : ℕ) : Formalism.L2.Theta.minfDensity N ≠ 0 := by sorry
