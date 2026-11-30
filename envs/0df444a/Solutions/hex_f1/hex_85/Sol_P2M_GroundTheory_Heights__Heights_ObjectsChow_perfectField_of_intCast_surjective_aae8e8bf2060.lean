-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ObjectsChow_perfectField_of_intCast_surjective_aae8e8bf2060
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:59:20.556144+00:00
-- url     : https://prove2.me/submissions/c39c6b19-1d36-48a1-9dab-59f5fc41844d

import Mathlib
import Definitions.hex_7f.hex_13.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsChowDegreeSection
import Definitions.hex_67.hex_de.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsChowDegreeClosedPoint
import Definitions.hex_18.hex_71.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsReductionModP
import Definitions.hex_5c.hex_11.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsSectionCycleModP
import Definitions.hex_12.hex_ba.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsPointLengthModP
import Definitions.hex_ae.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSupp
import Definitions.hex_b8.hex_fa.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PChowDegreeGeoNum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open GroundTheory.Heights₂.Heights.ObjectsChow
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Geo (MRing PBlk IsMultiProjPrime geoNum divSupp multAt)
namespace GroundTheory.Heights₂.Heights.ObjectsChow
theorem _root_.solution (F : Type) [Field F] (p : ℕ) (hp : p.Prime)
    (hs : Function.Surjective (Int.castRingHom F)) (h0 : ((p : ℤ) : F) = 0) : PerfectField F := by
  have := Fact.mk hp
  have : CharP F p := (CharP.charP_iff_prime_eq_zero hp).mpr (by exact_mod_cast h0)
  have hcomp : (ZMod.castHom (dvd_refl p) F).comp (Int.castRingHom (ZMod p)) = Int.castRingHom F :=
    RingHom.ext_int _ _
  have hsurj : Function.Surjective (ZMod.castHom (dvd_refl p) F) := by
    refine Function.Surjective.of_comp (g := Int.castRingHom (ZMod p)) ?_
    rw [← RingHom.coe_comp, hcomp]
    exact hs
  have : Finite F := Finite.of_surjective _ hsurj
  infer_instance
end GroundTheory.Heights₂.Heights.ObjectsChow
