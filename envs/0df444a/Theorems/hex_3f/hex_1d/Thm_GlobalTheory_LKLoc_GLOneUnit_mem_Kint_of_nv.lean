-- Prove2me | Theorems.hex_3f.hex_1d.Thm_GlobalTheory_LKLoc_GLOneUnit_mem_Kint_of_nv
-- name    : GlobalTheory.LKLoc.GLOneUnit.mem_Kint_of_nv
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T00:22:39.527213+00:00
-- url     : https://prove2.me/theorems/3f1ddc1f-4b53-5649-b3c7-14fadae9ad44
-- title:
--   GLOne Unit: mem Kint of nv
-- statement:
--   The GLOne Unit construction uses the mem Kint of nv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NvEqOneOfIsCompact.lean#L39-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NvEqOneOfIsCompact.lean#L39-L60

import Mathlib
import Definitions.hex_93.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MaxWeightGL1EqOne
import Definitions.hex_59.hex_d4.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_UnrExtC
import Definitions.hex_a4.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NvEqOneOfIsCompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.DiscreteGroups.LocalClassField Matrix GlobalTheory.LKLoc
noncomputable section
open GlobalTheory GlobalTheory.LKLoc GlobalTheory.LKLoc.GLOneUnit
variable (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] (PadicAlgCl p)) (r : ℕ)

theorem GlobalTheory.LKLoc.GLOneUnit.mem_Kint_of_nv (g : GL (Fin 1) (Kn p K r)) (h : nv p K r g = 1) : g ∈ Kint p K 1 r := by sorry
