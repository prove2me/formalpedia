-- Prove2me | Theorems.hex_2f.hex_aa.Thm_GlobalTheory_DenseHt_nonzeroLocus_nonempty
-- name    : GlobalTheory.DenseHt.nonzeroLocus_nonempty
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-05T20:16:12.041519+00:00
-- url     : https://prove2.me/theorems/2faab6a5-094c-5357-b144-48f20ab26c00
-- title:
--   Dense Ht: nonzero Locus nonempty
-- statement:
--   The Dense Ht construction uses the nonzero Locus nonempty property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SelfIntersectionUpperDenseSmall.lean#L13-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SelfIntersectionUpperDenseSmall.lean#L13-L23

import Mathlib
import Definitions.hex_55.hex_06.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__VolHomog_f929d41cd7910941
import Definitions.hex_a6.hex_a0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__VolGe_c283be8826040447
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_76.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallSectionHeightLowerBoundStatement
import Definitions.hex_57.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfIntersectionUpperDenseSmall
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

theorem GlobalTheory.DenseHt.nonzeroLocus_nonempty {X : Scheme.{0}} [IsIntegral X] {M : LB X} (s : M.Sec) (hs : s ≠ 0) :
    (Out.nonzeroLocus s : Set X).Nonempty := by sorry
