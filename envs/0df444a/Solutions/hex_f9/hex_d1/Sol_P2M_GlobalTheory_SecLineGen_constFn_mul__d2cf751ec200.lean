-- Prove2me | solution 1 for P2M_GlobalTheory_SecLineGen_constFn_mul__d2cf751ec200
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T08:46:27.933801+00:00
-- url     : https://prove2.me/submissions/8b91ef3b-a9d2-4ef8-b436-0d601cddc777

import Mathlib
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_5b.hex_a2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_FlagBasis
import Definitions.hex_86.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_EigLatBasis
import Definitions.hex_a2.hex_97.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_SecGeneratesOfNeZeroOnClosedFibre

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory
open GlobalTheory.SecLineGen
namespace GlobalTheory.SecLineGen
theorem _root_.solution {V : Type} [CommRing V] {X : Scheme.{0}} (π : X ⟶ Sp V) (U : X.Opens)
    (a b : V) : constFn π U (a * b) = constFn π U a * constFn π U b := by
  first
  | exact map_mul _ a b
  | (unfold constFn; exact map_mul _ a b)
  | (simp only [constFn, map_mul])
  | (unfold constFn; simp)
  | (unfold constFn Sp; done)
end GlobalTheory.SecLineGen
