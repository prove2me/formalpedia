-- Prove2me | Theorems.hex_44.hex_1b.Thm_GlobalTheory_SqZeroAgree_fromSpec_over
-- name    : GlobalTheory.SqZeroAgree.fromSpec_over
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T22:37:36.878302+00:00
-- url     : https://prove2.me/theorems/441b6ce7-3a10-47f1-b36b-9862b96b4389
-- title:
--   Sq Zero Agree: from Spec over
-- statement:
--   The Sq Zero Agree construction uses the from Spec over property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompEqOfSqZeroAgreePairs.lean#L40-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompEqOfSqZeroAgreePairs.lean#L40-L45

import Mathlib
import Definitions.hex_02.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotCompactOfMEqOne
import Definitions.hex_ba.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FormallyUnramifiedMulN
import Definitions.hex_d9.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompEqOfSqZeroAgreePairs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.SqZeroAgree
open GlobalTheory.MulUnramified
variable {C C₀ : Type} [CommRing C] [CommRing C₀] (π : C →+* C₀)

theorem GlobalTheory.SqZeroAgree.fromSpec_over (X : Over (Sp C)) {V : X.left.Opens} (hV : IsAffineOpen V) :
    hV.fromSpec ≫ X.hom = spMap (alg X V) := by sorry
