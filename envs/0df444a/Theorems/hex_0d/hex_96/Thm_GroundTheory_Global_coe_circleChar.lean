-- Prove2me | Theorems.hex_0d.hex_96.Thm_GroundTheory_Global_coe_circleChar
-- name    : GroundTheory.Global.coe_circleChar
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T05:52:45.732556+00:00
-- url     : https://prove2.me/theorems/0d96805b-1f78-50e7-a135-5b6fc51a8d3c
-- title:
--   Global: coe circle Char
-- statement:
--   The Global construction uses the coe circle Char property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/RayClassDensity.lean#L42-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/RayClassDensity.lean#L42-L44

import Mathlib
import Definitions.hex_5f.hex_dc.Def_GroundTheory_GlobalFields_TateThesis_PrimeSumBounded
import Definitions.hex_87.hex_5c.Def_GroundTheory_GlobalFields_TateThesis_HeckeCharRayClass
import Definitions.hex_72.hex_8b.Def_GroundTheory_GlobalFields_TateThesis_DegreeOneDensity
import Definitions.hex_8b.hex_33.Def_GroundTheory_GlobalFields_TateThesis_RayClassDensity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set
open GroundTheory GroundTheory.Global
open IdeleGroup
noncomputable section
variable {A : Type*} [AddCommGroup A] [Finite A]
variable {G : Type*} [CommGroup G] [Finite G]

theorem GroundTheory.Global.coe_circleChar (φ : AddChar (Additive G) ℂ) (g : G) :
    (circleChar φ g : ℂ) = φ (Additive.ofMul g) := by sorry
