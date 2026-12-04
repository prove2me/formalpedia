-- Prove2me | Theorems.hex_45.hex_77.Thm_GroundTheory_Global_map_finiteEmbedding_eq_uniformizerClass
-- name    : GroundTheory.Global.map_finiteEmbedding_eq_uniformizerClass
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T05:42:04.843486+00:00
-- url     : https://prove2.me/theorems/4577f2ee-41c9-5a62-87eb-187402715e4a
-- title:
--   Global: map finite Embedding eq uniformizer Class
-- statement:
--   The Global construction uses the map finite Embedding eq uniformizer Class property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/RayClassDensity.lean#L127-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/RayClassDensity.lean#L127-L136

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

theorem GroundTheory.Global.map_finiteEmbedding_eq_uniformizerClass {v : HeightOneSpectrum (𝓞 K)}
    (hv : v ∉ ramifiedPrimes q hq hK) {π : (v.adicCompletion K)ˣ}
    (hπ : Valued.v (π : v.adicCompletion K) = WithZero.exp (-1 : ℤ)) :
    q (finiteEmbedding v π) = uniformizerClass q v := by sorry
