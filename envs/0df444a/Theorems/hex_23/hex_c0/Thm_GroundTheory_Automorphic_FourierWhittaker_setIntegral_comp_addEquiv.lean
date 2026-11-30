-- Prove2me | Theorems.hex_23.hex_c0.Thm_GroundTheory_Automorphic_FourierWhittaker_setIntegral_comp_addEquiv
-- name    : GroundTheory.Automorphic.FourierWhittaker.setIntegral_comp_addEquiv
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T22:01:11.666636+00:00
-- url     : https://prove2.me/theorems/23c0af20-cc75-549f-8680-27967ef49085
-- title:
--   Fourier Whittaker: set Integral comp add Equiv
-- statement:
--   The Fourier Whittaker construction uses the set Integral comp add Equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/IsAddFundamentalDomainImageOfMapVecLattice.lean#L85-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/IsAddFundamentalDomainImageOfMapVecLattice.lean#L85-L122

import Mathlib
import Definitions.hex_89.hex_f9.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces
import Definitions.hex_60.hex_cd.Def_GroundTheory_AutomorphicForms_FourierWhittaker_IsAddFundamentalDomainImageOfMapVecLattice
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Topology Set Filter IsDedekindDomain
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.FourierWhittaker
set_option linter.unusedSectionVars false
variable (K : Type*) [Field K] [NumberField K] (ι : Type*) [Fintype ι]
variable {K ι}

theorem GroundTheory.Automorphic.FourierWhittaker.setIntegral_comp_addEquiv (T : (ι → 𝔸[K]) ≃+ (ι → 𝔸[K])) (hT : Continuous T)
    (hT' : Continuous T.symm)
    (hTD : IsAddFundamentalDomain (vecLattice K ι) (T '' vecDomain K ι) (vecMeasure K ι))
    {f : (ι → 𝔸[K]) → ℂ} (hf : ∀ ξ ∈ vecLattice K ι, ∀ x, f (ξ + x) = f x) :
    ∫ x in vecDomain K ι, f (T x) ∂vecMeasure K ι = ∫ x in vecDomain K ι, f x ∂vecMeasure K ι := by sorry
