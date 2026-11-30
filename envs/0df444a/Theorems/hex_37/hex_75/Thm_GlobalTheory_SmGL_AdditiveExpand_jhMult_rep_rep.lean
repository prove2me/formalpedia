-- Prove2me | Theorems.hex_37.hex_75.Thm_GlobalTheory_SmGL_AdditiveExpand_jhMult_rep_rep
-- name    : GlobalTheory.SmGL.AdditiveExpand.jhMult_rep_rep
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T14:37:26.136046+00:00
-- url     : https://prove2.me/theorems/37753faa-6983-5f42-a886-dc22e142a856
-- title:
--   Additive Expand: jh Mult rep rep
-- statement:
--   The Additive Expand construction uses the jh Mult rep rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AdditiveFamilyFunctionDeterminedConstituents.lean#L19-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AdditiveFamilyFunctionDeterminedConstituents.lean#L19-L24

import Mathlib
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_e2.hex_de.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SmRep
import Definitions.hex_47.hex_14.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdditiveFamilyFunctionDeterminedConstituents
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open GlobalTheory.PRep GlobalTheory.JHMult
open GlobalTheory GlobalTheory.SmGL
open GlobalTheory.SmGL.AdditiveExpand
variable {G : Type} [Group G] [TopologicalSpace G]
open Classical

theorem GlobalTheory.SmGL.AdditiveExpand.jhMult_rep_rep (c d : IrrCl G) : jhMult c.rep.ρ d.rep.ρ = if c = d then 1 else 0 := by sorry
