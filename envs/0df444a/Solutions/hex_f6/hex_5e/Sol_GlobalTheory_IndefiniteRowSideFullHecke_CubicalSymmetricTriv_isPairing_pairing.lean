-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.CubicalSymmetricTriv.isPairing_pairing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T01:25:37.159855+00:00
-- url     : https://prove2.me/submissions/b83c47cb-4254-415b-a16b-d09a0e9d908b

import Mathlib
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_ee.hex_a4.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_CubicalSymmetricTriv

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
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.CubicalSymmetricTriv
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {S : Scheme.{0}} {G : Over S} [GrpObj G] [IsCommMonObj G] {L : RigLB G}
  (c : CubicalStr G L)
namespace GlobalTheory.IndefiniteRowSideFullHecke.CubicalSymmetricTriv
theorem _root_.solution (N : ℕ) {T : Over S} (x x' : T ⟶ G) (hx : x ^ N = 1) (hx' : x' ^ N = 1) :
    IsPairing c N x x' (pairing c N x x' hx hx') :=
  (existsUnique_isPairing c N x x' hx hx').exists.choose_spec
end GlobalTheory.IndefiniteRowSideFullHecke.CubicalSymmetricTriv
