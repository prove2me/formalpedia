-- Prove2me | Theorems.hex_1b.hex_e2.Thm_GroundTheory_Automorphic_CuspidalProjection_integrableOn_constantTermL2
-- name    : GroundTheory.Automorphic.CuspidalProjection.integrableOn_constantTermL2
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T22:53:54.36947+00:00
-- url     : https://prove2.me/theorems/1be2921b-ee09-5b2e-ba52-ead52413726d
-- title:
--   Cuspidal Projection: integrable On constant Term L2
-- statement:
--   The Cuspidal Projection construction uses the integrable On constant Term L2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalProjection/Global.lean#L104-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalProjection/Global.lean#L104-L110

import Mathlib
import Definitions.hex_e0.hex_d7.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness
import Definitions.hex_ad.hex_f1.Def_GroundTheory_AutomorphicForms_CuspidalProjection_Unfold
import Definitions.hex_9f.hex_41.Def_GroundTheory_AutomorphicForms_SupercuspidalCoefficients
import Definitions.hex_8c.hex_93.Def_GroundTheory_AutomorphicForms_CuspidalProjection_ContinuousFiniteAdeleSingleAdd
import Definitions.hex_31.hex_24.Def_GroundTheory_AutomorphicForms_RealIwasawaIntegration
import Definitions.hex_a6.hex_8e.Def_GroundTheory_AutomorphicForms_CuspidalProjection_Global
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
open scoped ENNReal Pointwise InnerProductSpace ComplexConjugate NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.CuspidalProjection
open Reduction AutomorphicForm CuspidalSpectrum RightCosetSpace
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
local notation "Γ₁" => rationalGLOne K n
variable (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure]

theorem GroundTheory.Automorphic.CuspidalProjection.integrableOn_constantTermL2 (φ : Lp ℂ 2 (quotientMeasure Γ₁ μ)) (r : ℕ)
    {S : Set (normOneGL K n)} (hS : IsCompact S) : IntegrableOn (constantTermL2 μ r φ) S μ := by sorry
