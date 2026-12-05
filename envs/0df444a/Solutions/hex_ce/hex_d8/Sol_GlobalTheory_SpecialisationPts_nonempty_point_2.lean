-- Prove2me | solution 2 for GlobalTheory.SpecialisationPts.nonempty_point
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-05T11:54:50.051719+00:00
-- url     : https://prove2.me/submissions/7177f8fc-425d-4b2d-b0d8-1e1d6421c0e6

import Mathlib
import Definitions.hex_bf.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DetJacMatCoordsEqTransitionJacobianDet
import Definitions.hex_7a.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ThetaFrameValueEqUnitSmoothConnectedBase
import Definitions.hex_07.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyAndIsPreconnected
import Theorems.hex_11.hex_73.Thm_GlobalTheory_ContRoot_nonempty_algHom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory GlobalTheory.SpecialisationPts
open GlobalTheory.AffinePoints GlobalTheory.CxPts
theorem _root_.solution (B : Type) [CommRing B] [Nontrivial B] [Algebra ℂ B]
    [Algebra.FiniteType ℂ B] : Nonempty (B →ₐ[ℂ] ℂ) := by
  first
  | exact (GlobalTheory.ContRoot.nonempty_algHom B)
  | (intros; exact (GlobalTheory.ContRoot.nonempty_algHom B))
  | (apply GlobalTheory.ContRoot.nonempty_algHom <;> first | assumption | infer_instance)
