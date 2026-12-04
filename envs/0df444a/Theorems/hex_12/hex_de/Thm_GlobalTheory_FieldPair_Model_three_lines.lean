-- Prove2me | Theorems.hex_12.hex_de.Thm_GlobalTheory_FieldPair_Model_three_lines
-- name    : GlobalTheory.FieldPair.Model.three_lines
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T13:47:59.22462+00:00
-- url     : https://prove2.me/theorems/12def7aa-bf15-579e-91c3-92fae7970cbd
-- title:
--   Model: three lines
-- statement:
--   The Model construction uses the three lines property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsPlacePlane.lean#L184-L218
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsPlacePlane.lean#L184-L218

import Mathlib
import Definitions.hex_10.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLocModelIsPrimeOf
import Definitions.hex_89.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocModelLocRingAndExistsTrBasis
import Definitions.hex_a3.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsPlacePlane
import Theorems.hex_0e.hex_ad.Thm_GlobalTheory_IsSmoothBlowupSeq_single

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory.Cartier GlobalTheory.TopForm GlobalTheory.Discrepancy
open GlobalTheory GlobalTheory.FieldPair GlobalTheory.FieldPair.Model
variable {k K : Type} [Field k] [Field K] {c : k →+* K} {n : ℕ}

theorem GlobalTheory.FieldPair.Model.three_lines [PerfectField k] (E : Place c) {x : Fin 2 → K} (hx : TrBasis c x) :
    ∃ a b : K, a ∈ E.ring ∧ b ∈ E.ring ∧ dForm c ![a, b] ≠ 0 ∧ ∀ s : ℚ,
      E.disc (dForm c ![a, b])
        (Finsupp.single a s + Finsupp.single b s + Finsupp.single (b - a) s) = 1 - 3 * s ∧
      ∀ R : Subring K, E.Contains R → 2 / 3 ≤ s → ¬ Klt c 2 R (dForm c ![a, b])
        (Finsupp.single a s + Finsupp.single b s + Finsupp.single (b - a) s) := by sorry
