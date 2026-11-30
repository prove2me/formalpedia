-- Prove2me | Theorems.hex_25.hex_2f.Thm_GlobalTheory_CompanionTheory_Ar_Flat_SumRoots_homog_one
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.SumRoots.homog_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T21:50:23.622142+00:00
-- url     : https://prove2.me/theorems/252fa383-2d97-57a9-a115-6cf0bfe6b8b7
-- title:
--   Sum Roots: homog one
-- statement:
--   The Sum Roots construction uses the homog one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/IntersectionFamilyMultilinear.lean#L20-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/IntersectionFamilyMultilinear.lean#L20-L24

import Mathlib
import Definitions.hex_bf.hex_6c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsPowSubMemSpanOfIsUnitModOfIsAlgClosed
import Definitions.hex_6d.hex_8a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_RationalSections_ThmISt
import Definitions.hex_e3.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IntersectionFamilyFlatHermStatement
import Definitions.hex_37.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IntersectionFamilyMultilinear
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2 GlobalTheory.CompanionTheory.Ar.Flat
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.SumRoots
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem GlobalTheory.CompanionTheory.Ar.Flat.SumRoots.homog_one : IsMultiHomog (1 : MRing ι) (fun _ => 0) := by sorry
