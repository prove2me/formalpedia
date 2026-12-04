-- Prove2me | Theorems.hex_0a.hex_f5.Thm_P2M_GroundTheory_Arith_SchemeCoh_idealPowOfMem___608a97889f3c
-- name    : P2M_GroundTheory_Arith_SchemeCoh_idealPowOfMem___608a97889f3c
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T21:55:22.198743+00:00
-- url     : https://prove2.me/theorems/0af51605-ef8e-566b-ac97-41318e6a49d2
-- title:
--   P2 M Ground Theory Arith Scheme Coh ideal Pow Of Mem   608a97889f3c: P2 M Ground Theory Arith Scheme Coh ideal Pow Of Mem   608a97889f3c
-- statement:
--   The P2 M Ground Theory Arith Scheme Coh ideal Pow Of Mem   608a97889f3c construction uses the P2 M Ground Theory Arith Scheme Coh ideal Pow Of Mem   608a97889f3c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/FormalIdealMul.lean#L35-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/FormalIdealMul.lean#L35-L37

import Mathlib
import Definitions.hex_60.hex_f0.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_FormalIdeal
import Definitions.hex_4b.hex_70.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_FormalIdealMul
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
variable {X : Scheme.{u}} {A : Type u} [CommRing A] [IsNoetherianRing A] [X.Over (Spec (.of A))]
attribute [local instance] algebraOfOver
variable (I : Ideal A) (F : X.Modules)

theorem P2M_GroundTheory_Arith_SchemeCoh_idealPowOfMem___608a97889f3c {k : ℕ} (a : A) (ha : a ∈ I ^ k) :
    idealPowOfMem I F a ha ≫ idealPowι I F k = smulHom F (algebraMap A Γ(X, ⊤) a) := by sorry

alias «GroundTheory».«Arith».«SchemeCoh».«idealPowOfMem_ι» := P2M_GroundTheory_Arith_SchemeCoh_idealPowOfMem___608a97889f3c
