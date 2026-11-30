-- Prove2me | Theorems.hex_27.hex_78.Thm_UpperTheory_finiteAdele_units_open_subgroup_basis
-- name    : UpperTheory.finiteAdele_units_open_subgroup_basis
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T02:31:44.076971+00:00
-- url     : https://prove2.me/theorems/277837b7-035e-4e5f-a19c-2f596e2a70e5
-- title:
--   Upper Theory: finite Adele units open subgroup basis
-- statement:
--   The Upper Theory construction uses the finite Adele units open subgroup basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/FiniteAdeleUnitsOpenSubgroupBasis.lean#L49-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/FiniteAdeleUnitsOpenSubgroupBasis.lean#L49-L57

import Mathlib
import Definitions.hex_18.hex_d1.Def_GroundTheory_GlobalFields_TateThesis_IdeleMeasure
import Definitions.hex_f3.hex_b0.Def_Development_AutomorphicArithmetic_DivisorFrames_FiniteAdeleUnitsOpenSubgroupBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open scoped RestrictedProduct

theorem UpperTheory.finiteAdele_units_open_subgroup_basis :
    ∀ (E : Type) [Field E] [NumberField E], ∀ W ∈ nhds (1 : (FiniteAdeleRing (𝓞 E) E)ˣ), ∃ U : OpenSubgroup (FiniteAdeleRing (𝓞 E) E)ˣ, (U : Set (FiniteAdeleRing (𝓞 E) E)ˣ) ⊆ W := by sorry
