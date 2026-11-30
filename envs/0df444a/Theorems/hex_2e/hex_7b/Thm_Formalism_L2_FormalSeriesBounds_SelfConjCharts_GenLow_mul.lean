-- Prove2me | Theorems.hex_2e.hex_7b.Thm_Formalism_L2_FormalSeriesBounds_SelfConjCharts_GenLow_mul
-- name    : Formalism.L2.FormalSeriesBounds.SelfConjCharts.GenLow.mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T23:55:40.569148+00:00
-- url     : https://prove2.me/theorems/2e7b3263-0132-4c73-a8a9-05d3633ed6a1
-- title:
--   Gen Low: mul
-- statement:
--   The Gen Low construction uses the mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/GenIntSPsubst.lean#L32-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/GenIntSPsubst.lean#L32-L43

import Definitions.hex_be.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_PowerSeriesFrobeniusCongruence
import Definitions.hex_87.hex_b2.Def_Formalism_LocalToGlobal_CharacterGerms_SubstSubst
import Definitions.hex_54.hex_ce.Def_Formalism_SharpRestriction_GrowthBounds_GenIntSPsubst
import Theorems.hex_d3.hex_e8.Thm_Formalism_BaseCaseIdentities_HasWtG_mul
import Theorems.hex_48.hex_3f.Thm_Formalism_BaseCaseIdentities_HasWt_mul
import Theorems.hex_db.hex_a2.Thm_Formalism_BaseCaseIdentities_OrdGE_mul
import Theorems.hex_5f.hex_1e.Thm_Formalism_G_LogCR_Agree_mul
import Theorems.hex_bb.hex_13.Thm_Formalism_L2_FormalSeriesBounds_EqOn_mul
import Theorems.hex_d3.hex_c3.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_mul
import Theorems.hex_f2.hex_37.Thm_ReciprocityTheory_PGsh_IsIntegralMat_mul
import Theorems.hex_1d.hex_1d.Thm_ReciprocityTheory_PGsh_Up_MulStable_mul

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
variable {C : Type} [Field C]
variable {V : VF C}

theorem Formalism.L2.FormalSeriesBounds.SelfConjCharts.GenLow.mul {N : ℕ} {A R : MvPowerSeries (Fin 2) C} (hA : GenLow V N A) (hR : IntS V R) :
    GenLow V N (A * R) := by sorry
