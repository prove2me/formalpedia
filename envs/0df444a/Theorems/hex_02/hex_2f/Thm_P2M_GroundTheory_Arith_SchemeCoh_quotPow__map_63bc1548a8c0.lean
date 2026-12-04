-- Prove2me | Theorems.hex_02.hex_2f.Thm_P2M_GroundTheory_Arith_SchemeCoh_quotPow__map_63bc1548a8c0
-- name    : P2M_GroundTheory_Arith_SchemeCoh_quotPow__map_63bc1548a8c0
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T15:33:00.710202+00:00
-- url     : https://prove2.me/theorems/022f9862-9d8b-59ba-8aa7-65b27018d5b3
-- title:
--   P2 M Ground Theory Arith Scheme Coh quot Pow  map 63bc1548a8c0: P2 M Ground Theory Arith Scheme Coh quot Pow  map 63bc1548a8c0
-- statement:
--   The P2 M Ground Theory Arith Scheme Coh quot Pow  map 63bc1548a8c0 construction uses the P2 M Ground Theory Arith Scheme Coh quot Pow  map 63bc1548a8c0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/FormalIdeal.lean#L130-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/FormalIdeal.lean#L130-L131

import Mathlib
import Definitions.hex_5d.hex_d4.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_HasFiniteBiproductsModules
import Definitions.hex_60.hex_f0.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_FormalIdeal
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
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits
universe u
noncomputable section
variable {X : Scheme.{u}}
variable {A : Type u} [CommRing A] [IsNoetherianRing A] [X.Over (Spec (.of A))]
attribute [local instance] algebraOfOver
variable (I : Ideal A) (F : X.Modules)

theorem P2M_GroundTheory_Arith_SchemeCoh_quotPow__map_63bc1548a8c0 (n : ℕ) : quotPowπ I F (n + 1) ≫ quotPowMap I F n = quotPowπ I F n := by sorry

alias «GroundTheory».«Arith».«SchemeCoh».«quotPowπ_map» := P2M_GroundTheory_Arith_SchemeCoh_quotPow__map_63bc1548a8c0
