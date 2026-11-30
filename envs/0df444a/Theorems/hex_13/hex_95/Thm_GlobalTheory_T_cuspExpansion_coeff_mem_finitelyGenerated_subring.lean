-- Prove2me | Theorems.hex_13.hex_95.Thm_GlobalTheory_T_cuspExpansion_coeff_mem_finitelyGenerated_subring
-- name    : GlobalTheory.T.cuspExpansion_coeff_mem_finitelyGenerated_subring
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T22:19:54.755789+00:00
-- url     : https://prove2.me/theorems/13958631-25af-500d-8b60-754a611852f0
-- title:
--   T: cusp Expansion coeff mem finitely Generated subring
-- statement:
--   The T construction uses the cusp Expansion coeff mem finitely Generated subring property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CuspExpansionCoeffMemFinitelyGeneratedSubringStatement.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CuspExpansionCoeffMemFinitelyGeneratedSubringStatement.lean#L12-L13

import Mathlib
import Definitions.hex_a2.hex_45.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CuspExpansionCoeffMemFinitelyGeneratedSubring
import Definitions.hex_56.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaActRefl
import Definitions.hex_72.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemRingOfInR
import Definitions.hex_7b.hex_33.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModQPrin
import Definitions.hex_ee.hex_96.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModJTau
import Definitions.hex_85.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CuspExpansionCoeffMemFinitelyGeneratedSubringStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups ModularForm Manifold BigOperators
open GlobalTheory.QFam GlobalTheory.WpFam GlobalTheory.KZ GlobalTheory.FN
open ReciprocityTheory.ChartRestriction.L1 (DD jT IsMF)
open ModularForm (E₄ E₆)
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.cuspExpansion_coeff_mem_finitelyGenerated_subring : ∀ (Ω : Type) [Field Ω] (ε : Ω →+* ℂ) (f : ℍ → ℂ) (h : HahnSeries ℚ Ω), InR ε.range f → IsExp ε f h → ∃ S : Finset Ω, ∀ r, h.coeff r ∈ Subring.closure (S : Set Ω) := by sorry
