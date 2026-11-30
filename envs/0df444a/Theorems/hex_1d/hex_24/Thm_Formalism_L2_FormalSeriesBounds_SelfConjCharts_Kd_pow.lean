-- Prove2me | Theorems.hex_1d.hex_24.Thm_Formalism_L2_FormalSeriesBounds_SelfConjCharts_Kd_pow
-- name    : Formalism.L2.FormalSeriesBounds.SelfConjCharts.Kd.pow
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T00:09:11.101134+00:00
-- url     : https://prove2.me/theorems/1d2455c2-fc0d-5b91-ae20-50991de12023
-- title:
--   Kd: pow
-- statement:
--   The Kd construction uses the pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoeffGaugeSquareLowDegree.lean#L25-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoeffGaugeSquareLowDegree.lean#L25-L28

import Definitions.hex_11.hex_5d.Def_Formalism_SharpRestriction_GrowthBounds_CoeffIdentitySelfConjOfTwo
import Definitions.hex_9d.hex_67.Def_Formalism_SharpRestriction_GrowthBounds_CoeffGaugeSquareLowDegree
import Theorems.hex_0a.hex_50.Thm_Formalism_BaseCaseIdentities_HasWtG_pow
import Theorems.hex_70.hex_f1.Thm_Formalism_BaseCaseIdentities_HasWt_pow
import Theorems.hex_aa.hex_42.Thm_Formalism_BaseCaseIdentities_OrdGE_pow
import Theorems.hex_6d.hex_fa.Thm_Formalism_L2_FormalSeriesBounds_EqOn_pow
import Theorems.hex_66.hex_df.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_pow
import Theorems.hex_e6.hex_f8.Thm_ReciprocityTheory_PGsh_Up_MulStable_pow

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
open Formalism.IncomingBounds
open Formalism.L2.FormalSeriesBounds.SelfConjCharts
open MvPowerSeries
variable {C : Type} [Field C] {d : ℕ} {I : Fin 2 → Type} [∀ g, Fintype (I g)] {κ : Type} [Fintype κ]

theorem Formalism.L2.FormalSeriesBounds.SelfConjCharts.Kd.pow {m : ℕ} {f : MvPowerSeries (Fin 2) C} (hf : Kd m f) (k : ℕ) : Kd (m * k) (f ^ k) := by sorry
