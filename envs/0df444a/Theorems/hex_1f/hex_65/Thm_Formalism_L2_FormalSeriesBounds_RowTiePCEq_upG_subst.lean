-- Prove2me | Theorems.hex_1f.hex_65.Thm_Formalism_L2_FormalSeriesBounds_RowTiePCEq_upG_subst
-- name    : Formalism.L2.FormalSeriesBounds.RowTiePCEq.upG_subst
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T08:53:23.045666+00:00
-- url     : https://prove2.me/theorems/1f65cbb5-8eb6-4f8f-b731-f1638661c712
-- title:
--   Row Tie PCEq: up G subst
-- statement:
--   The Row Tie PCEq construction uses the up G subst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePCEqOf.lean#L52-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePCEqOf.lean#L52-L56

import Definitions.hex_03.hex_80.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGerm
import Definitions.hex_84.hex_5e.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieCartTop
import Definitions.hex_7d.hex_53.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePCEqOf
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst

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
open Formalism.IncomingBounds PartialDerivEval
variable {C : Type} [Field C]
open Formalism.L2.FormalSeriesBounds.RowTiePCEq
variable {d : ℕ} {I : Fin 2 → Type} [∀ g, Fintype (I g)]

theorem Formalism.L2.FormalSeriesBounds.RowTiePCEq.upG_subst {σ : Type} [Finite σ] (g : Fin 2) {a : σ → MvPowerSeries (I g) C}
    (ha : ∀ s, MvPowerSeries.constantCoeff (a s) = 0) (f : MvPowerSeries σ C) :
    upG g (MvPowerSeries.subst a f) = MvPowerSeries.subst (fun s => upG g (a s)) f := by sorry
