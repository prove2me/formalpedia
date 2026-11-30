-- Prove2me | Theorems.hex_01.hex_05.Thm_Formalism_L2_FormalSeriesBounds_RootsP_mm_mul_series
-- name    : Formalism.L2.FormalSeriesBounds.RootsP.mm_mul_series
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T23:21:26.77213+00:00
-- url     : https://prove2.me/theorems/0105f9b7-a5db-540d-b9fd-1f85fb97949f
-- title:
--   Roots P: mm mul series
-- statement:
--   The Roots P construction uses the mm mul series property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/MmMulSeries.lean#L73-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/MmMulSeries.lean#L73-L78

import Definitions.hex_4a.hex_d6.Def_Formalism_LocalToGlobal_CharacterGerms_CoeffFirstPairingLinear
import Definitions.hex_2a.hex_96.Def_Formalism_LocalToGlobal_CharacterGerms_MmMulSeries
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
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.RootsP
variable {C : Type} [Field C] {V : VF C}

theorem Formalism.L2.FormalSeriesBounds.RootsP.mm_mul_series {σ : Type} {A B : MvPowerSeries σ C} (hA : ∀ μ, V.MM (MvPowerSeries.coeff μ A))
    (hB : ∀ μ, V.Ge 0 (MvPowerSeries.coeff μ B)) : ∀ μ, V.MM (MvPowerSeries.coeff μ (A * B)) := by sorry
