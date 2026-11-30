-- Prove2me | Theorems.hex_1a.hex_a7.Thm_P2M_GroundTheory_Arith_SchemeCoh_FiniteH_of_shortExact__4b0d9f4ac105
-- name    : P2M_GroundTheory_Arith_SchemeCoh_FiniteH_of_shortExact__4b0d9f4ac105
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T11:30:29.385145+00:00
-- url     : https://prove2.me/theorems/1aa70f9e-ae40-53aa-b4bb-ff71c12cc43c
-- title:
--   P2 M Ground Theory Arith Scheme Coh Finite H of short Exact  4b0d9f4ac105: P2 M Ground Theory Arith Scheme Coh Finite H of short Exact  4b0d9f4ac105
-- statement:
--   The P2 M Ground Theory Arith Scheme Coh Finite H of short Exact  4b0d9f4ac105 construction uses the P2 M Ground Theory Arith Scheme Coh Finite H of short Exact  4b0d9f4ac105 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/CohFinite.lean#L63-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/CohFinite.lean#L63-L67

import Mathlib
import Definitions.hex_b3.hex_fe.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_ExistsGeneratingSectionsTwist
import Definitions.hex_d7.hex_a6.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_CohFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits Abelian
universe w' u
noncomputable section
variable {X : Scheme.{u}} [HasExt.{w'} (Sheaf (Opens.grothendieckTopology X.toTopCat) AddCommGrpCat.{u})]
  (A : Type*) [CommRing A] [Algebra A Γ(X, ⊤)]
variable {A}
variable [IsNoetherianRing A]

theorem P2M_GroundTheory_Arith_SchemeCoh_FiniteH_of_shortExact__4b0d9f4ac105 {S : ShortComplex X.Modules} (hS : S.ShortExact)
    (h₁ : FiniteH.{w'} A S.X₁) (h₂ : FiniteH.{w'} A S.X₂) : FiniteH.{w'} A S.X₃ := by sorry

alias «GroundTheory».«Arith».«SchemeCoh».«FiniteH».«of_shortExact₃» := P2M_GroundTheory_Arith_SchemeCoh_FiniteH_of_shortExact__4b0d9f4ac105
