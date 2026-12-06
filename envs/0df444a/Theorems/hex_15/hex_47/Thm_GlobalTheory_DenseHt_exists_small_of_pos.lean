-- Prove2me | Theorems.hex_15.hex_47.Thm_GlobalTheory_DenseHt_exists_small_of_pos
-- name    : GlobalTheory.DenseHt.exists_small_of_pos
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-05T20:15:19.435717+00:00
-- url     : https://prove2.me/theorems/15471a36-c1ca-5473-8e53-9ba7e3d28706
-- title:
--   Dense Ht: exists small of pos
-- statement:
--   The Dense Ht construction uses the exists small of pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SelfIntersectionUpperDenseSmall.lean#L25-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SelfIntersectionUpperDenseSmall.lean#L25-L35

import Mathlib
import Definitions.hex_55.hex_06.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__VolHomog_f929d41cd7910941
import Definitions.hex_a6.hex_a0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__VolGe_c283be8826040447
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_76.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallSectionHeightLowerBoundStatement
import Definitions.hex_57.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfIntersectionUpperDenseSmall
import Theorems.hex_93.hex_91.Thm_GlobalTheory_Cartier_IsRegularFn_pow
import Theorems.hex_32.hex_27.Thm_GlobalTheory_IsGenerated_pow
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ArInt
open GlobalTheory GlobalTheory.DenseHt

theorem GlobalTheory.DenseHt.exists_small_of_pos {k : Type} [CommRing k] {X : Scheme.{0}} {p : X ⟶ Sp k} (L : HermLB p) (D : ℕ)
    (h : 0 < arVol L D) : ∃ m : ℕ, 1 ≤ m ∧ ∃ s ∈ (L.pow m).smallSec, s ≠ 0 := by sorry
