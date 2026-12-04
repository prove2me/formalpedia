-- Prove2me | Theorems.hex_45.hex_95.Thm_GroundTheory_Automorphic_Spherical_satakeParameter_unique
-- name    : GroundTheory.Automorphic.Spherical.satakeParameter_unique
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T05:32:24.49469+00:00
-- url     : https://prove2.me/theorems/4595122e-39af-597d-b8a0-ffefe48df310
-- title:
--   Spherical: satake Parameter unique
-- statement:
--   The Spherical construction uses the satake Parameter unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/Satake.lean#L196-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/Satake.lean#L196-L203

import Mathlib
import Definitions.hex_ea.hex_ec.Def_GroundTheory_AutomorphicForms_SatakeTriangular
import Definitions.hex_69.hex_22.Def_GroundTheory_AutomorphicForms_Spherical
import Definitions.hex_d1.hex_9b.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsSideLast
import Definitions.hex_74.hex_40.Def_GroundTheory_AutomorphicForms_Satake
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
universe u
open GroundTheory GroundTheory.Automorphic
open MeasureTheory GLnLocal Iwasawa HeckeAlgebra HeckeAlgebraLevel AddMonoidAlgebra
open GroundTheory.Automorphic.Spherical
variable {n : ℕ}
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)]
  {μ : Measure (GL (Fin n) F)} [μ.IsHaarMeasure]

theorem GroundTheory.Automorphic.Spherical.satakeParameter_unique {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (GL (Fin n) F) V} (hK : fixedVectors ρ (integralGL F n) ≠ ⊥)
    {z z' : Fin n → ℂˣ} (hz : IsSatakeParameter ρ μ z) (hz' : IsSatakeParameter ρ μ z') :
    ∃ σ : Equiv.Perm (Fin n), z' = z ∘ σ := by sorry
