-- Prove2me | Theorems.hex_24.hex_dc.Thm_GlobalTheory_CompanionTheory_Ar_ClSch_genMap_toStalk
-- name    : GlobalTheory.CompanionTheory.Ar.ClSch.genMap_toStalk
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T09:31:32.901486+00:00
-- url     : https://prove2.me/theorems/24dc515e-b76c-4849-b5e2-aca0f80f39a6
-- title:
--   Cl Sch: gen Map to Stalk
-- statement:
--   The Cl Sch construction uses the gen Map to Stalk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsProperIntegralModel.lean#L394-L407
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsProperIntegralModel.lean#L394-L407

import Mathlib
import Definitions.hex_43.hex_97.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_CoordsAt
import Definitions.hex_d5.hex_54.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsProperIntegralModel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.ClSch
open AlgebraicGeometry CategoryTheory
variable {Ω : Type} [Field Ω] {X : Scheme.{0}}

theorem GlobalTheory.CompanionTheory.Ar.ClSch.genMap_toStalk {B : Type} [CommRing B] (θ : B →+* Ω) (p : Spec (.of B))
    (h : genPt (Spec.map (CommRingCat.ofHom θ)) ⤳ p) (b : B) :
    genMap (Spec.map (CommRingCat.ofHom θ)) ⟨p, h⟩ ((StructureSheaf.toStalk B p).hom b) = θ b := by sorry
