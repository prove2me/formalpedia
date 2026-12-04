-- Prove2me | Theorems.hex_19.hex_52.Thm_P2M_GroundTheory_Arith_SchemeCoh_range_idealPow__app_7f80f50bdee3
-- name    : P2M_GroundTheory_Arith_SchemeCoh_range_idealPow__app_7f80f50bdee3
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T15:33:30.354323+00:00
-- url     : https://prove2.me/theorems/1952a6ad-9187-5f95-895e-0dc86b92328a
-- title:
--   P2 M Ground Theory Arith Scheme Coh range ideal Pow  app 7f80f50bdee3: P2 M Ground Theory Arith Scheme Coh range ideal Pow  app 7f80f50bdee3
-- statement:
--   The P2 M Ground Theory Arith Scheme Coh range ideal Pow  app 7f80f50bdee3 construction uses the P2 M Ground Theory Arith Scheme Coh range ideal Pow  app 7f80f50bdee3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/FormalIdeal.lean#L154-L199
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/FormalIdeal.lean#L154-L199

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
variable [F.IsQuasicoherent]

theorem P2M_GroundTheory_Arith_SchemeCoh_range_idealPow__app_7f80f50bdee3 {V : X.Opens} (hV : IsAffineOpen V) (n : ℕ) :
    Set.range ((idealPowι I F n).app V) =
      ((Ideal.map (toFunctions V) (I ^ n) • ⊤ : Submodule Γ(X, V) Γ(F, V)) : Set Γ(F, V)) := by sorry

alias «GroundTheory».«Arith».«SchemeCoh».«range_idealPowι_app» := P2M_GroundTheory_Arith_SchemeCoh_range_idealPow__app_7f80f50bdee3
