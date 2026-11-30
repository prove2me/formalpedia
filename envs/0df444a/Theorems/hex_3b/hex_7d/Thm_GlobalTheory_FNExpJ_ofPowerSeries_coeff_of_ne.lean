-- Prove2me | Theorems.hex_3b.hex_7d.Thm_GlobalTheory_FNExpJ_ofPowerSeries_coeff_of_ne
-- name    : GlobalTheory.FNExpJ.ofPowerSeries_coeff_of_ne
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:39:08.181896+00:00
-- url     : https://prove2.me/theorems/3b7d464c-d668-42d5-924f-0e070486b1d3
-- title:
--   FNExp J: of Power Series coeff of ne
-- statement:
--   The FNExp J construction uses the of Power Series coeff of ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsIntegralCuspExpansionJInvariant.lean#L18-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsIntegralCuspExpansionJInvariant.lean#L18-L23

import Mathlib
import Definitions.hex_56.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaActRefl
import Definitions.hex_72.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemRingOfInR
import Definitions.hex_7b.hex_33.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModQPrin
import Definitions.hex_ee.hex_96.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModJTau
import Definitions.hex_62.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ModularJExpansionAndPolynomialAndIsIntegral
import Definitions.hex_cc.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIntegralCuspExpansionJInvariant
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
noncomputable section
open GlobalTheory GlobalTheory.FNExpJ
variable {Ω : Type} [Field Ω]

theorem GlobalTheory.FNExpJ.ofPowerSeries_coeff_of_ne (P : PowerSeries Ω) {r : ℚ} (hr : ∀ n : ℕ, (n : ℚ) ≠ r) :
    (HahnSeries.ofPowerSeries ℚ Ω P).coeff r = 0 := by sorry
