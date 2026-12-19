-- Prove2me | Theorems.hex_31.hex_a3.Thm_GroundTheory_Automorphic_GJStandardLCuspidal_inner_ae
-- name    : GroundTheory.Automorphic.GJStandardLCuspidal.inner_ae
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-19T00:29:58.121007+00:00
-- url     : https://prove2.me/theorems/31a33659-4a20-50c3-b4bb-51f4b6371ea3
-- title:
--   GJStandard LCuspidal: inner ae
-- statement:
--   The GJStandard LCuspidal construction uses the inner ae property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJStandardLCuspidalGen.lean#L177-L182
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJStandardLCuspidalGen.lean#L177-L182

import Mathlib
import Definitions.hex_4a.hex_ee.Def_GroundTheory_AutomorphicForms_GL2_GJStandardL
import Definitions.hex_52.hex_48.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_CuspidalRepBasic
import Definitions.hex_f2.hex_d5.Def_GroundTheory_AutomorphicForms_GL2Classical_HeckeSatakeRep
import Definitions.hex_d1.hex_0b.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLCuspidalGen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter NumberField IsDedekindDomain
open GroundTheory.Automorphic GroundTheory.Automorphic.HeckeAlgebra
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GJStandardLCuspidal
noncomputable section
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
open AutomorphicForm CuspidalSpectrum RightCosetSpace
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
variable (μ : Measure (Reduction.normOneGL K n)) [μ.IsHaarMeasure]

theorem GroundTheory.Automorphic.GJStandardLCuspidal.inner_ae {α : Type*} [MeasurableSpace α] {m : Measure α} (a b : Lp ℂ 2 m) (A B' : α → ℂ)
    (ha : a =ᵐ[m] A) (hb : b =ᵐ[m] B') :
    ∫ q, inner ℂ (a q) (b q) ∂m = ∫ q, starRingEnd ℂ (A q) * B' q ∂m := by sorry
