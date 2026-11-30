-- Prove2me | Theorems.hex_2e.hex_cc.Thm_GlobalTheory_GamMul_toGL_val
-- name    : GlobalTheory.GamMul.toGL_val
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T06:37:03.938721+00:00
-- url     : https://prove2.me/theorems/2ecc39ee-74d5-571e-84d6-3f5f71052f1a
-- title:
--   Gam Mul: to GL val
-- statement:
--   The Gam Mul construction uses the to GL val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsCuspSpaceBot.lean#L35-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsCuspSpaceBot.lean#L35-L38

import Mathlib
import Definitions.hex_02.hex_86.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsSelfDualFor
import Definitions.hex_48.hex_35.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvCut
import Definitions.hex_bd.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCuspSpaceBot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel Matrix MeasureTheory
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.Whittaker GlobalTheory.LocLanglands
open GlobalTheory GlobalTheory.GamMul
variable {R : Type} [CommRing R]

theorem GlobalTheory.GamMul.toGL_val {n : ℕ} (g : GL (Fin n) R) : toGL (g : Matrix (Fin n) (Fin n) R) = g := by sorry
