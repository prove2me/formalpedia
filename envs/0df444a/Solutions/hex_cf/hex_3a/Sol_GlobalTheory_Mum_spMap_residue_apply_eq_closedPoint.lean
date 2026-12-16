-- Prove2me | solution 1 for GlobalTheory.Mum.spMap_residue_apply_eq_closedPoint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T09:19:50.6176+00:00
-- url     : https://prove2.me/submissions/fa7d81c2-a85a-4cf3-846b-8d86356c9754

import Mathlib
import Definitions.hex_eb.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuasiCompact
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_97.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpMapFactorResidueFieldOfClosedPoint
import Definitions.hex_02.hex_27.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsReducedAlgebraOfSmoothOfIsNoetherianRing
import Definitions.hex_8c.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIsoOfIsIsoOnGeometricFibresOfSmoothStatement
import Definitions.hex_cc.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftImmersionOfReducedStatement
import Definitions.hex_f8.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedPointRangeEqFixedGroupImageStatement
import Definitions.hex_83.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackIsoBaseChangeOverReducedClosedFibre

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
open GlobalTheory GlobalTheory.Mum
namespace GlobalTheory.Mum
theorem _root_.solution (R : Type) [CommRing R] [IsLocalRing R] (w : Sp (ResidueField R)) :
    spMap (residue R) w = closedPoint R :=
  IsLocalRing.PrimeSpectrum.comap_residue _ _
end GlobalTheory.Mum
