-- Prove2me | Theorems.hex_44.hex_d3.Thm_GroundTheory_Automorphic_MultiplicityOne_map_integrated_of_left_invariant
-- name    : GroundTheory.Automorphic.MultiplicityOne.map_integrated_of_left_invariant
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-19T01:22:27.273483+00:00
-- url     : https://prove2.me/theorems/44d33d69-268a-5ed3-8497-167215108421
-- title:
--   Multiplicity One: map integrated of left invariant
-- statement:
--   The Multiplicity One construction uses the map integrated of left invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MultiplicityOne/ArchTypeExists.lean#L22-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MultiplicityOne/ArchTypeExists.lean#L22-L38

import Mathlib
import Definitions.hex_56.hex_e8.Def_GroundTheory_AutomorphicForms_MultiplicityOne_FinitePart
import Definitions.hex_1d.hex_13.Def_GroundTheory_AutomorphicForms_WhittakerCriterion
import Definitions.hex_a2.hex_d4.Def_GroundTheory_AutomorphicForms_MultiplicityOne_NormOne
import Definitions.hex_19.hex_d5.Def_GroundTheory_AutomorphicForms_MultiplicityOne_ArchTypeExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology Function
open NumberField IsDedekindDomain
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.MultiplicityOne
open Reduction AutomorphicForm CuspidalSpectrum FourierWhittaker
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {σ : UnitaryRep (normOneGL K n) H}
variable {μ : Measure (normOneGL K n)} [μ.IsHaarMeasure]

theorem GroundTheory.Automorphic.MultiplicityOne.map_integrated_of_left_invariant {f : CompactlySupportedContinuousMap (normOneGL K n) ℂ}
    {h : normOneGL K n} (hf : ∀ x, f (h⁻¹ * x) = f x) (v : H) :
    σ h (σ.integrated μ (UnitaryRep.ccToL1 μ f) v) = σ.integrated μ (UnitaryRep.ccToL1 μ f) v := by sorry
