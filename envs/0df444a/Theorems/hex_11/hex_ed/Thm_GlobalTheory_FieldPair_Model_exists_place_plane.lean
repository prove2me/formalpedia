-- Prove2me | Theorems.hex_11.hex_ed.Thm_GlobalTheory_FieldPair_Model_exists_place_plane
-- name    : GlobalTheory.FieldPair.Model.exists_place_plane
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T13:48:24.072332+00:00
-- url     : https://prove2.me/theorems/11ed17b8-f574-5b43-a1c5-5c66d870a59a
-- title:
--   Model: exists place plane
-- statement:
--   The Model construction uses the exists place plane property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsPlacePlane.lean#L220-L243
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsPlacePlane.lean#L220-L243

import Mathlib
import Definitions.hex_10.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLocModelIsPrimeOf
import Definitions.hex_89.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocModelLocRingAndExistsTrBasis
import Definitions.hex_a3.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsPlacePlane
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

theorem GlobalTheory.FieldPair.Model.exists_place_plane :
    Nonempty (Place (Cartier.constFn (spMap (algebraMap k (Polynomial (Polynomial k)))))) ∧
    ∃ x : Fin 2 → (Sp (Polynomial (Polynomial k))).functionField,
      TrBasis (Cartier.constFn (spMap (algebraMap k (Polynomial (Polynomial k))))) x := by sorry
