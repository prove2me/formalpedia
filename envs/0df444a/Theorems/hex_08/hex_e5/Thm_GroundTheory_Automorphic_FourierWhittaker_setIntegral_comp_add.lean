-- Prove2me | Theorems.hex_08.hex_e5.Thm_GroundTheory_Automorphic_FourierWhittaker_setIntegral_comp_add
-- name    : GroundTheory.Automorphic.FourierWhittaker.setIntegral_comp_add
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T22:02:23.44283+00:00
-- url     : https://prove2.me/theorems/08e5ce86-7d37-5355-afb5-6af0daf33586
-- title:
--   Fourier Whittaker: set Integral comp add
-- statement:
--   The Fourier Whittaker construction uses the set Integral comp add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/Series.lean#L71-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/Series.lean#L71-L80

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

theorem GroundTheory.Automorphic.FourierWhittaker.setIntegral_comp_add (a : ι → 𝔸[K]) {h : (ι → 𝔸[K]) → ℂ}
    (hh : ∀ ξ ∈ vecLattice K ι, ∀ x, h (ξ + x) = h x) :
    ∫ x in vecDomain K ι, h (x + a) ∂vecMeasure K ι = ∫ x in vecDomain K ι, h x ∂vecMeasure K ι := by sorry
