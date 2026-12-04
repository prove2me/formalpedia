-- Prove2me | Theorems.hex_00.hex_7a.Thm_P2M_GroundTheory_Arith_SchemeCoh_surjective_formal_P_2b7a300ce1e0
-- name    : P2M_GroundTheory_Arith_SchemeCoh_surjective_formal_P_2b7a300ce1e0
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T13:58:16.655503+00:00
-- url     : https://prove2.me/theorems/007a2440-3b4b-5cfb-85b7-3893f261ec12
-- title:
--   P2 M Ground Theory Arith Scheme Coh surjective formal P 2b7a300ce1e0: P2 M Ground Theory Arith Scheme Coh surjective formal P 2b7a300ce1e0
-- statement:
--   The P2 M Ground Theory Arith Scheme Coh surjective formal P 2b7a300ce1e0 construction uses the P2 M Ground Theory Arith Scheme Coh surjective formal P 2b7a300ce1e0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/FormalCompare.lean#L45-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/FormalCompare.lean#L45-L48

import Mathlib
import Definitions.hex_57.hex_3c.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_FormalTower
import Definitions.hex_b8.hex_b8.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_FormalCompare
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
attribute [local instance] algebraOfOver
variable {A : Type u} [CommRing A] [IsNoetherianRing A] (I : Ideal A) {X : Scheme.{u}}
  [X.Over (Spec (.of A))] (F : X.Modules) (q : ℕ)

theorem P2M_GroundTheory_Arith_SchemeCoh_surjective_formal_P_2b7a300ce1e0 (n : ℕ) : Function.Surjective (formalτP I F q n) := by sorry

alias «GroundTheory».«Arith».«SchemeCoh».«surjective_formalτP» := P2M_GroundTheory_Arith_SchemeCoh_surjective_formal_P_2b7a300ce1e0
