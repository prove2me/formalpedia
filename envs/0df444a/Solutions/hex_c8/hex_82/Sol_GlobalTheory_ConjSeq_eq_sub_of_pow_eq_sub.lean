-- Prove2me | solution 1 for GlobalTheory.ConjSeq.eq_sub_of_pow_eq_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-11T05:00:39.775779+00:00
-- url     : https://prove2.me/submissions/096288f8-2ce7-4a88-921e-7c405c45c3d7

import Mathlib
import Definitions.hex_16.hex_6a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ConjugateFiltration_730f943eeb300716
import Definitions.hex_e0.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDeRhamSheafIffAlt
import Definitions.hex_9e.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsionTowersOfDivisibleGroup
import Definitions.hex_fc.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ComparisonMemCechHodgeFiltration
import Definitions.hex_62.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StructureSheafComparisonInjective
import Definitions.hex_ee.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsClosedPowTransitionOfFrobeniusKillsClassStatement
import Definitions.hex_5c.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowEqOfKaehlerDEqZeroSmoothAffineOpenStatement
import Definitions.hex_18.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemHodgeFiltrationOneOfAbsoluteFrobeniusPullZero
import Theorems.hex_91.hex_8b.Thm_GlobalTheory_Cartier_CartierDiv_Eff_eq_zero
import Theorems.hex_7c.hex_c4.Thm_GlobalTheory_Cartier_CartierDiv_VanishesOn_eq_zero
import Theorems.hex_2d.hex_fd.Thm_GlobalTheory_ConjSeq_frobR_apply
import Theorems.hex_19.hex_e6.Thm_GlobalTheory_HasQExpansion_eq_zero
import Theorems.hex_0a.hex_0d.Thm_GlobalTheory_KS_Sym_Der_eq_zero
import Theorems.hex_21.hex_b1.Thm_GlobalTheory_LogDR_IsNabla_eq_zero
import Theorems.hex_62.hex_af.Thm_GlobalTheory_PsiCompare_LevelOneEq_eq_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.ConjSeq GlobalTheory.AbDual
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ConjSeq
namespace GlobalTheory.ConjSeq
theorem _root_.solution (p : ℕ) [Fact p.Prime] {B : Type} [CommRing B] [IsReduced B]
    (hB : (p : B) = 0) {c x y : B} (h : c ^ p = x ^ p - y ^ p) : c = x - y := by
  have e : (c - (x - y)) ^ p = 0 := by
    rw [← frobR_apply p B hB, map_sub, map_sub, frobR_apply, frobR_apply, frobR_apply, h, sub_self]
  exact sub_eq_zero.1 (IsReduced.eq_zero _ ⟨p, e⟩)
end GlobalTheory.ConjSeq
