-- Prove2me | Theorems.hex_39.hex_b2.Thm_P2M_GroundTheory_Arith_SchemeCoh_idealPowMul___5a364340bdf9
-- name    : P2M_GroundTheory_Arith_SchemeCoh_idealPowMul___5a364340bdf9
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T15:44:57.089714+00:00
-- url     : https://prove2.me/theorems/39b2dc20-9ee4-594f-8a2b-a371a2672589
-- title:
--   P2 M Ground Theory Arith Scheme Coh ideal Pow Mul   5a364340bdf9: P2 M Ground Theory Arith Scheme Coh ideal Pow Mul   5a364340bdf9
-- statement:
--   The P2 M Ground Theory Arith Scheme Coh ideal Pow Mul   5a364340bdf9 construction uses the P2 M Ground Theory Arith Scheme Coh ideal Pow Mul   5a364340bdf9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/FormalIdeal.lean#L116-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/FormalIdeal.lean#L116-L119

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

theorem P2M_GroundTheory_Arith_SchemeCoh_idealPowMul___5a364340bdf9 {k n : ℕ} (a : A) (ha : a ∈ I ^ k) :
    idealPowMul I F a ha ≫ idealPowι I F (n + k) =
      idealPowι I F n ≫ smulHom F (algebraMap A Γ(X, ⊤) a) := by sorry

alias «GroundTheory».«Arith».«SchemeCoh».«idealPowMul_ι» := P2M_GroundTheory_Arith_SchemeCoh_idealPowMul___5a364340bdf9
