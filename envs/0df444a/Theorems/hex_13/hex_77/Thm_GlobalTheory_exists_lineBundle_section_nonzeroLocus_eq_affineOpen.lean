-- Prove2me | Theorems.hex_13.hex_77.Thm_GlobalTheory_exists_lineBundle_section_nonzeroLocus_eq_affineOpen
-- name    : GlobalTheory.exists_lineBundle_section_nonzeroLocus_eq_affineOpen
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:39:38.342141+00:00
-- url     : https://prove2.me/theorems/13777c4b-a412-525b-8ee6-18684a10d83e
-- title:
--   Global Theory: exists line Bundle section nonzero Locus eq affine Open
-- statement:
--   The Global Theory construction uses the exists line Bundle section nonzero Locus eq affine Open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLineBundleSectionNonzeroLocusEqAffineOpenA.lean#L12-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLineBundleSectionNonzeroLocusEqAffineOpenA.lean#L12-L19

import Mathlib
import Definitions.hex_88.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SameIdIff
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_bc.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineOpenMeetingFibresIsNonvanishingLocusStatement
import Definitions.hex_ee.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLineBundleSectionNonzeroLocusEqAffineOpenA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.DualCon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory

theorem GlobalTheory.exists_lineBundle_section_nonzeroLocus_eq_affineOpen :
    ∀ (R : Type) [CommRing R] [IsNoetherianRing R] [IsDomain R] [IsIntegrallyClosed R]
      (A : Over (Sp R)) [GrpObj A], IsAbelianScheme A → ∀ V : A.left.Opens, IsAffineOpen V →
      (∀ s : Sp R, ∃ x ∈ V, A.hom x = s) →
      ∃ M : LB A.left, M.IsLB ∧ ∃ s : LB.Sec M, Out.nonzeroLocus s = V := by sorry
