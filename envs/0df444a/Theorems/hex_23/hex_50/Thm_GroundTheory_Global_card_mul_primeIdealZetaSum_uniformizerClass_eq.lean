-- Prove2me | Theorems.hex_23.hex_50.Thm_GroundTheory_Global_card_mul_primeIdealZetaSum_uniformizerClass_eq
-- name    : GroundTheory.Global.card_mul_primeIdealZetaSum_uniformizerClass_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T05:40:04.868719+00:00
-- url     : https://prove2.me/theorems/23506412-95c5-50e8-98c2-46263757db37
-- title:
--   Global: card mul prime Ideal Zeta Sum uniformizer Class eq
-- statement:
--   The Global construction uses the card mul prime Ideal Zeta Sum uniformizer Class eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/RayClassDensity.lean#L168-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/RayClassDensity.lean#L168-L206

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

theorem GroundTheory.Global.card_mul_primeIdealZetaSum_uniformizerClass_eq (c : G) {s : ℝ} (hs : 1 < s) :
    (Nat.card G : ℂ) *
      (({v | v ∉ ramifiedPrimes q hq hK ∧ uniformizerClass q v = c} : Set _).primeIdealZetaSum s :
        ℂ) =
      ∑ φ : AddChar (Additive G) ℂ, φ (-Additive.ofMul c) * ∑' v, goodTerm q hq hK φ s v := by sorry
