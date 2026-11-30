-- Prove2me | Theorems.hex_24.hex_78.Thm_P2M_GlobalTheory_HomFixUniv_MapIff_eval__mul_of_isHomogeneous__b5a3d4896c25
-- name    : P2M_GlobalTheory_HomFixUniv_MapIff_eval__mul_of_isHomogeneous__b5a3d4896c25
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:11:21.122053+00:00
-- url     : https://prove2.me/theorems/2478a40c-03be-537b-bfcc-68a34b7b0eed
-- title:
--   P2 M Global Theory Hom Fix Univ Map Iff eval  mul of is Homogeneous  b5a3d4896c25: P2 M Global Theory Hom Fix Univ Map Iff eval  mul of is Homogeneous  b5a3d4896c25
-- statement:
--   The P2 M Global Theory Hom Fix Univ Map Iff eval  mul of is Homogeneous  b5a3d4896c25 construction uses the P2 M Global Theory Hom Fix Univ Map Iff eval  mul of is Homogeneous  b5a3d4896c25 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VanishingFormsIffProportionalPullbacks.lean#L14-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VanishingFormsIffProportionalPullbacks.lean#L14-L24

import Mathlib
import Definitions.hex_c8.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoordComp
import Definitions.hex_99.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsHomOfVeryAmpleBy
import Definitions.hex_79.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishingFormsIffProportionalPullbacks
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
open GlobalTheory.EndLoc
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Out
open GlobalTheory.HomFixMat GlobalTheory.HomFixUniv
noncomputable section
open GlobalTheory GlobalTheory.HomFixUniv GlobalTheory.HomFixUniv.MapIff

theorem P2M_GlobalTheory_HomFixUniv_MapIff_eval__mul_of_isHomogeneous__b5a3d4896c25 {R S σ : Type} [CommRing R] [CommRing S] [Fintype σ] (g : R →+* S)
    (x : σ → S) (u : S) {F : MvPolynomial σ R} {d : ℕ} (hF : F.IsHomogeneous d) :
    MvPolynomial.eval₂ g (fun j => u * x j) F = u ^ d * MvPolynomial.eval₂ g x F := by sorry

alias «GlobalTheory».«HomFixUniv».«MapIff».«eval₂_mul_of_isHomogeneous'» := P2M_GlobalTheory_HomFixUniv_MapIff_eval__mul_of_isHomogeneous__b5a3d4896c25
