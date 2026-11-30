-- Prove2me | Theorems.hex_23.hex_7e.Thm_GroundTheory_Automorphic_Spherical_integral_minusculeHecke_mul_sphericalWhittaker_torusPow
-- name    : GroundTheory.Automorphic.Spherical.integral_minusculeHecke_mul_sphericalWhittaker_torusPow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-30T15:47:11.300505+00:00
-- url     : https://prove2.me/theorems/237e587e-3b53-5d18-8778-7a34565bca7f
-- title:
--   Spherical: integral minuscule Hecke mul spherical Whittaker torus Pow
-- statement:
--   The Spherical construction uses the integral minuscule Hecke mul spherical Whittaker torus Pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MacdonaldWhittaker.lean#L265-L313
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MacdonaldWhittaker.lean#L265-L313

import Mathlib
import Definitions.hex_7f.hex_1d.Def_GroundTheory_AutomorphicForms_MacdonaldFormula
import Definitions.hex_4d.hex_0d.Def_GroundTheory_AutomorphicForms_MacdonaldWhittaker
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
open GroundTheory.Automorphic.Spherical
open MeasureTheory Matrix GLnLocal Iwasawa HeckeAlgebra AddMonoidAlgebra Finset
open scoped ValuativeRel
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
local notation "π" => (GLnLocal.uniformizer F : F)
attribute [local instance] GroundTheory.Automorphic.Spherical.fintypeResidue''
variable [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)]
  {μ : Measure (GL (Fin n) F)} [μ.IsHaarMeasure]

theorem GroundTheory.Automorphic.Spherical.integral_minusculeHecke_mul_sphericalWhittaker_torusPow {ψ₀ : AddChar F ℂ}
    (hψ₀ : ∀ x ∈ 𝒪[F], ψ₀ x = 1) (hψ₁ : ∃ x : F, π * x ∈ 𝒪[F] ∧ ψ₀ x ≠ 1) (z : Fin n → ℂˣ)
    {r : ℕ} (hr : r ≤ n) (l : Fin n → ℤ) :
    ∫ x, (minusculeHecke μ r : HeckeAlgebra μ) x * sphericalWhittaker ψ₀ z (torusPow F n l * x) ∂μ =
      evalAt z (satakeTransform μ (minusculeHecke μ r)) * sphericalWhittaker ψ₀ z (torusPow F n l) := by sorry
