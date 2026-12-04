-- Prove2me | Theorems.hex_31.hex_ff.Thm_GroundTheory_Global_classChar_toIdele
-- name    : GroundTheory.Global.classChar_toIdele
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:29:54.915482+00:00
-- url     : https://prove2.me/theorems/31ff3dfa-053f-5f14-b9e0-fe0e1493601b
-- title:
--   Global: class Char to Idele
-- statement:
--   The Global construction uses the class Char to Idele property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/RayClassDensity.lean#L104-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/RayClassDensity.lean#L104-L106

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
variable {K : Type*} [Field K] [NumberField K]
variable {G : Type*} [CommGroup G] [Finite G] (q : IdeleGroup K →* G)
  (hq : IsOpen (q.ker : Set (IdeleGroup K))) (hK : (IdeleGroup.diagonal K).range ≤ q.ker)
include hq hK

theorem GroundTheory.Global.classChar_toIdele (φ : AddChar (Additive G) ℂ) (x : IdeleGroup K) :
    ((classChar q hq hK φ).toIdele x : ℂ) = φ (Additive.ofMul (q x)) := by sorry
