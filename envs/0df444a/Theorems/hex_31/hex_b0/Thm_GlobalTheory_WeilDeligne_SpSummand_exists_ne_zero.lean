-- Prove2me | Theorems.hex_31.hex_b0.Thm_GlobalTheory_WeilDeligne_SpSummand_exists_ne_zero
-- name    : GlobalTheory.WeilDeligne.SpSummand.exists_ne_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T06:11:35.252226+00:00
-- url     : https://prove2.me/theorems/31b059f4-3bcb-53a5-b32f-720675fe84c7
-- title:
--   Sp Summand: exists ne zero
-- statement:
--   The Sp Summand construction uses the exists ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MemOfLpCharLpSpEqSumList.lean#L86-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MemOfLpCharLpSpEqSumList.lean#L86-L94

import Mathlib
import Definitions.hex_d0.hex_38.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasNormGroups
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_c3.hex_79.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_BijectiveOfIntertwining
import Definitions.hex_5c.hex_26.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemOfLpCharLpSpEqSumList
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ValuativeRel Matrix Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.LocDict
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.WeilDeligne GlobalTheory.WeilDeligne.SpSummand
open TensorProduct Module
variable {G V V' : Type} [Monoid G] [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']

theorem GlobalTheory.WeilDeligne.SpSummand.exists_ne_zero {ρ : Representation ℂ G V} (hρ : ρ.IsIrreducible) : ∃ v : V, v ≠ 0 := by sorry
