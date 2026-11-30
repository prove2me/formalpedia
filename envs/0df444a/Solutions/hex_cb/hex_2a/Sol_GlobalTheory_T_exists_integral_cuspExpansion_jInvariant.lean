-- Prove2me | solution 1 for GlobalTheory.T.exists_integral_cuspExpansion_jInvariant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T13:19:13.607341+00:00
-- url     : https://prove2.me/submissions/9b930c6b-3f9c-4da0-89c2-a3b5bd1c94f0

import Mathlib
import Definitions.hex_cc.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIntegralCuspExpansionJInvariant
import Definitions.hex_56.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaActRefl
import Definitions.hex_72.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemRingOfInR
import Definitions.hex_7b.hex_33.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModQPrin
import Definitions.hex_ee.hex_96.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModJTau
import Definitions.hex_cc.hex_61.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIntegralCuspExpansionJInvariantStatement
import Theorems.hex_20.hex_bf.Thm_GlobalTheory_FNExpJ_expansion_j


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
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (Ω : Type) [Field Ω] (ε : Ω →+* ℂ), ∃ h : HahnSeries ℚ Ω, IsExp ε jT h ∧ h.coeff (-1) = 1 ∧ (∀ r : ℚ, r < -1 → h.coeff r = 0) ∧ ∀ r : ℚ, ∃ n : ℤ, h.coeff r = n := by
  first | exact @GlobalTheory.FNExpJ.expansion_j | exact GlobalTheory.FNExpJ.expansion_j | (intros; apply GlobalTheory.FNExpJ.expansion_j <;> assumption)
end _root_.GlobalTheory.T
