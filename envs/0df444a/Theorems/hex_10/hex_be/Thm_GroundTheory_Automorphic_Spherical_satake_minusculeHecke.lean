-- Prove2me | Theorems.hex_10.hex_be.Thm_GroundTheory_Automorphic_Spherical_satake_minusculeHecke
-- name    : GroundTheory.Automorphic.Spherical.satake_minusculeHecke
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-30T15:09:31.664978+00:00
-- url     : https://prove2.me/theorems/10bee0c2-878b-5d1c-84ac-26fea8601ccd
-- title:
--   Spherical: satake minuscule Hecke
-- statement:
--   The Spherical construction uses the satake minuscule Hecke property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/SphericalIntegral.lean#L86-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/SphericalIntegral.lean#L86-L127

import Mathlib
import Definitions.hex_12.hex_e1.Def_GroundTheory_AutomorphicForms_SphericalMinuscule
import Definitions.hex_48.hex_d0.Def_GroundTheory_AutomorphicForms_SphericalIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open MeasureTheory Matrix GLnLocal Iwasawa HeckeAlgebra AddMonoidAlgebra Polynomial
open ValuativeRel (valuation)
open scoped ValuativeRel Pointwise
open GroundTheory.Automorphic.Spherical
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
local notation "π" => (GLnLocal.uniformizer F : F)
variable [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)]
  {μ : Measure (GL (Fin n) F)} [μ.IsHaarMeasure]

theorem GroundTheory.Automorphic.Spherical.satake_minusculeHecke (k : ℕ) :
    satake μ (minusculeHecke μ k) = (μ.real (integralGL F n : Set (GL (Fin n) F)) : ℂ) •
      ∑ S ∈ Finset.univ.powersetCard k,
        ((Nat.card (Pairs S → 𝓀[F]) : ℂ) • monomial (lamS S)) := by sorry
