-- Prove2me | Theorems.hex_1e.hex_c3.Thm_GroundTheory_Automorphic_FourierWhittaker_setIntegral_comp_matVec
-- name    : GroundTheory.Automorphic.FourierWhittaker.setIntegral_comp_matVec
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T22:01:18.420257+00:00
-- url     : https://prove2.me/theorems/1ec358e0-644f-58b5-95c6-9d52f3a9dc09
-- title:
--   Fourier Whittaker: set Integral comp mat Vec
-- statement:
--   The Fourier Whittaker construction uses the set Integral comp mat Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/IsAddFundamentalDomainImageOfMapVecLattice.lean#L198-L207
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/IsAddFundamentalDomainImageOfMapVecLattice.lean#L198-L207

import Mathlib
import Definitions.hex_89.hex_f9.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces
import Definitions.hex_60.hex_cd.Def_GroundTheory_AutomorphicForms_FourierWhittaker_IsAddFundamentalDomainImageOfMapVecLattice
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
variable [DecidableEq ι]

theorem GroundTheory.Automorphic.FourierWhittaker.setIntegral_comp_matVec (M : GL ι K) {f : (ι → 𝔸[K]) → ℂ}
    (hf : ∀ ξ ∈ vecLattice K ι, ∀ x, f (ξ + x) = f x) :
    ∫ x in vecDomain K ι, f (matVec (M : Matrix ι ι K) x) ∂vecMeasure K ι =
      ∫ x in vecDomain K ι, f x ∂vecMeasure K ι := by sorry
