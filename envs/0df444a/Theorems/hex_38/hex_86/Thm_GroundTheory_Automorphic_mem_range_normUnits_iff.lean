-- Prove2me | Theorems.hex_38.hex_86.Thm_GroundTheory_Automorphic_mem_range_normUnits_iff
-- name    : GroundTheory.Automorphic.mem_range_normUnits_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-25T01:46:38.692149+00:00
-- url     : https://prove2.me/theorems/3886e75f-0513-49ca-8bcb-ed1b73b9d4dd
-- title:
--   Automorphic: mem range norm Units iff
-- statement:
--   The Automorphic construction uses the mem range norm Units iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HermitianClassification.lean#L38-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HermitianClassification.lean#L38-L45

import Mathlib
import Definitions.hex_42.hex_bc.Def_GroundTheory_AutomorphicForms_HermitianDisc
import Definitions.hex_63.hex_84.Def_GroundTheory_AutomorphicForms_HermitianWittExtension
import Definitions.hex_c8.hex_74.Def_GroundTheory_AutomorphicForms_HermitianSplit
import Definitions.hex_a4.hex_eb.Def_GroundTheory_LocalFields_HerbrandLocal
import Definitions.hex_0c.hex_c8.Def_GroundTheory_LocalFields_FiniteExtension
import Definitions.hex_c7.hex_99.Def_GroundTheory_LocalFields_UnramifiedHensel
import Definitions.hex_49.hex_8c.Def_GroundTheory_AutomorphicForms_HermitianClassification
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open Module GroundTheory.LocalField ValuativeRel IsLocalRing Polynomial
variable {F E : Type*} [Field F] [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E]

theorem GroundTheory.Automorphic.mem_range_normUnits_iff (u : Fˣ) :
    u ∈ (normUnits F E).range ↔ ∃ z : E, Algebra.norm F z = u := by sorry
