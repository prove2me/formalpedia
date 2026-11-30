-- Prove2me | Theorems.hex_09.hex_95.Thm_GroundTheory_Automorphic_FourierWhittaker_vecCoeff_eq_zero_of_not_isDual
-- name    : GroundTheory.Automorphic.FourierWhittaker.vecCoeff_eq_zero_of_not_isDual
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T22:02:23.693309+00:00
-- url     : https://prove2.me/theorems/0995c31c-a916-5e9d-b4b1-3255b14b3a9c
-- title:
--   Fourier Whittaker: vec Coeff eq zero of not is Dual
-- statement:
--   The Fourier Whittaker construction uses the vec Coeff eq zero of not is Dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/Series.lean#L154-L195
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/Series.lean#L154-L195

import Mathlib
import Definitions.hex_60.hex_cd.Def_GroundTheory_AutomorphicForms_FourierWhittaker_IsAddFundamentalDomainImageOfMapVecLattice
import Definitions.hex_1a.hex_7c.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharDual
import Definitions.hex_13.hex_f1.Def_GroundTheory_AutomorphicForms_FourierWhittaker_Series
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Topology Set Filter IsDedekindDomain
open scoped NumberField.AdeleRing FourierTransform
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.FourierWhittaker
variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]

theorem GroundTheory.Automorphic.FourierWhittaker.vecCoeff_eq_zero_of_not_isDual {f : (ι → 𝔸[K]) → ℂ}
    (hper : ∀ ξ ∈ vecLattice K ι, ∀ x, f (ξ + x) = f x)
    (hfin : ∀ x (z : ι → FiniteAdeleRing (𝓞 K) K), (∀ i, z i ∈ GroundTheory.Global.integralFiniteAdeles (𝓞 K) K) →
      f (x + fun i => GroundTheory.Global.finiteAdeleInr (z i)) = f x)
    {ξ : ι → K} (hξ : ¬ IsDual ξ) : vecCoeff f ξ = 0 := by sorry
