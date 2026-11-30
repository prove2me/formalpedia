-- Prove2me | Theorems.hex_33.hex_54.Thm_GroundTheory_Automorphic_FourierWhittaker_summable_vecCoeff_of_deriv
-- name    : GroundTheory.Automorphic.FourierWhittaker.summable_vecCoeff_of_deriv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T22:08:14.975894+00:00
-- url     : https://prove2.me/theorems/3354b093-e2a9-5b70-8586-6abdcc6d3a6b
-- title:
--   Fourier Whittaker: summable vec Coeff of deriv
-- statement:
--   The Fourier Whittaker construction uses the summable vec Coeff of deriv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/AdelicCharPairTorusPtSingle.lean#L182-L233
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/AdelicCharPairTorusPtSingle.lean#L182-L233

import Mathlib
import Definitions.hex_aa.hex_ff.Def_GroundTheory_AutomorphicForms_FourierWhittaker_AlgebraMapIntegerMemIntegralFiniteAdeles
import Definitions.hex_da.hex_0b.Def_GroundTheory_AutomorphicForms_FourierWhittaker_AdelicCharPairTorusPtSingle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.mixedEmbedding MeasureTheory Topology Set Filter IsDedekindDomain
  Module
open scoped NumberField.AdeleRing FourierTransform Real
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.FourierWhittaker
set_option linter.unusedSectionVars false
variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]

theorem GroundTheory.Automorphic.FourierWhittaker.summable_vecCoeff_of_deriv [DecidableEq ι] (F : List (ι × BIdx K) → (ι → 𝔸[K]) → ℂ)
    (hc : ∀ l, Continuous (F l)) (hper : ∀ l, ∀ ξ ∈ vecLattice K ι, ∀ x, F l (ξ + x) = F l x)
    (hfin : ∀ x (z : ι → FiniteAdeleRing (𝓞 K) K),
      (∀ i, z i ∈ GroundTheory.Global.integralFiniteAdeles (𝓞 K) K) →
        F [] (x + fun i => GroundTheory.Global.finiteAdeleInr (z i)) = F [] x)
    (hd : ∀ l p x, HasDerivAt (fun s : ℝ => F l (x + torusPt (Pi.single p s))) (F (p :: l) x) 0) :
    Summable (vecCoeff (F [])) := by sorry
