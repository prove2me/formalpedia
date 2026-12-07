-- Prove2me | Theorems.hex_01.hex_34.Thm_GlobalTheory_ThK_Bot_zpow_mem_of_nonneg
-- name    : GlobalTheory.ThK.Bot.zpow_mem_of_nonneg
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T13:48:31.083991+00:00
-- url     : https://prove2.me/theorems/0134c1c7-3229-5bde-9d0b-037f7892ed52
-- title:
--   Bot: zpow mem of nonneg
-- statement:
--   The Bot construction uses the zpow mem of nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SphericalFunctionLatticeSupport.lean#L42-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SphericalFunctionLatticeSupport.lean#L42-L46

import Mathlib
import Definitions.hex_bb.hex_75.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaOn
import Definitions.hex_ce.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndicatorIntMMemSB
import Definitions.hex_07.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SphericalFunctionLatticeSupport
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.Doubling GlobalTheory.ThK.Bot
open Formalism.L2.Host (aboveF)
open Formalism.UG (IsUnifV qV)
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Bot
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n d : ℕ}

theorem GlobalTheory.ThK.Bot.zpow_mem_of_nonneg {ϖ : Fv F v} (hϖ : ϖ ∈ v.adicCompletionIntegers F) {m : ℤ} (hm : 0 ≤ m) :
    ϖ ^ m ∈ v.adicCompletionIntegers F := by sorry
