-- Prove2me | solution 1 for SoberonConvexBody.Ellipsoid.ambientCharacter_sphere
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:47:58.576745+00:00
-- url     : https://prove2.me/submissions/d0ba7bfc-0abd-4ad5-b62c-c294fc18011e

import Definitions.hex_48.hex_bd.Def_SoberonConvexBody_EllipsoidExpansion
import Definitions.hex_0a.hex_1b.Def_SoberonConvexBody_PolarGeneral
import Definitions.hex_1a.hex_0e.Def_SoberonConvexBody_AffineBall

set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.Ellipsoid
open Set MeasureTheory
open scoped BigOperators
open Tensors SphereGeometry NearIdentity
namespace SoberonConvexBody.Ellipsoid
theorem _root_.solution (I : Walsh4.Index) (u : UnitSphere) :
    ambientCharacter I (u : E4) = coordinateCharacter I u := rfl
end SoberonConvexBody.Ellipsoid
