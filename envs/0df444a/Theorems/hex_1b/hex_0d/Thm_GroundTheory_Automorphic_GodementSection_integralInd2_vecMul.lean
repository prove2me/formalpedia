-- Prove2me | Theorems.hex_1b.hex_0d.Thm_GroundTheory_Automorphic_GodementSection_integralInd2_vecMul
-- name    : GroundTheory.Automorphic.GodementSection.integralInd2_vecMul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T10:21:39.142132+00:00
-- url     : https://prove2.me/theorems/1b0d90ae-5c02-5ea5-9d37-041a0bbe16d5
-- title:
--   Godement Section: integral Ind2 vec Mul
-- statement:
--   The Godement Section construction uses the integral Ind2 vec Mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GodementSectionUnramified.lean#L75-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GodementSectionUnramified.lean#L75-L92

import Mathlib
import Definitions.hex_06.hex_2d.Def_GroundTheory_AutomorphicForms_GL2_GodementSectionSplit
import Definitions.hex_68.hex_65.Def_GroundTheory_GlobalFields_TateThesis_EulerFactorsFinite
import Definitions.hex_31.hex_e3.Def_GroundTheory_AutomorphicForms_GL2_GodementSectionUnramified
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open scoped NumberField.AdeleRing Classical
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GodementSection
open GroundTheory.Global GroundTheory.Automorphic.Adele2 IdeleGroup
noncomputable section
variable {K : Type*} [Field K] [NumberField K]

theorem GroundTheory.Automorphic.GodementSection.integralInd2_vecMul {k : GL (Fin 2) (FiniteAdeleRing (𝓞 K) K)}
    (hk : k ∈ AdelicGLn.integralFiniteGL K 2) (b : FiniteAdeleRing (𝓞 K) K) :
    integralInd2 K (![0, b] ᵥ* (k : Matrix (Fin 2) (Fin 2) (FiniteAdeleRing (𝓞 K) K))) =
      integralInd K b := by sorry
