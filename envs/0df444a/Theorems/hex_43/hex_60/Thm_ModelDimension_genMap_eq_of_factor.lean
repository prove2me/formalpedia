-- Prove2me | Theorems.hex_43.hex_60.Thm_ModelDimension_genMap_eq_of_factor
-- name    : ModelDimension.genMap_eq_of_factor
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:23:06.396184+00:00
-- url     : https://prove2.me/theorems/436081e5-d01a-5c32-bd68-876664660722
-- title:
--   Model Dimension: gen Map eq of factor
-- statement:
--   The Model Dimension construction uses the gen Map eq of factor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CommonZeroEvaluation/GenMapEqOfFactor.lean#L11-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CommonZeroEvaluation/GenMapEqOfFactor.lean#L11-L30

import Mathlib
import Definitions.hex_9e.hex_36.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieLatticeEvalFractionField
import Definitions.hex_1f.hex_fc.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_GenMapEqOfFactor
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open GlobalTheory.CompanionTheory.Ar
noncomputable section
open ModelDimension

theorem ModelDimension.genMap_eq_of_factor {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
    {R : Type} [CommRing R] [IsLocalRing R] (φ : R →+* Ω) (z : Spec (CommRingCat.of R) ⟶ X)
    (hz : Spec.map (CommRingCat.ofHom φ) ≫ z = ξ) (hc : genPt ξ ⤳ centre z) :
    genMap ξ ⟨centre z, hc⟩ = φ.comp (Scheme.stalkClosedPointTo z).hom := by sorry
