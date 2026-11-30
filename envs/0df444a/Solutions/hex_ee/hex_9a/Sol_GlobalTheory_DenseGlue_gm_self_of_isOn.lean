-- Prove2me | solution 1 for GlobalTheory.DenseGlue.gm_self_of_isOn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T10:23:25.529021+00:00
-- url     : https://prove2.me/submissions/dbcdbcd1-1071-4847-8ad1-5acd51a6c4f4

import Mathlib
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_10.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WhiskerLeftEqLift
import Definitions.hex_19.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsLineBundleGeneratorExtendingDensePart
import Definitions.hex_ac.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLineBundleIsoNormalisedAlongSectionRetract
import Definitions.hex_d2.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitDvrOfCover
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open TopologicalSpace Opposite GlobalTheory.GenericExtend GlobalTheory.PicGlue
set_option backward.isDefEq.respectTransparency false
open GlobalTheory GlobalTheory.DenseGlue
namespace GlobalTheory.DenseGlue
theorem _root_.solution {P : Scheme.{0}} {W : P.Opens} {L : LB P} (hL : IsOn W L) (a : L.ι) (x : P)
    (hx : x ∈ L.U a) : gm (𝟙 P) x _ (L.g a a) = 1 :=
  mul_eq_left.1 (hL.coc x a a a hx hx hx)
end GlobalTheory.DenseGlue
