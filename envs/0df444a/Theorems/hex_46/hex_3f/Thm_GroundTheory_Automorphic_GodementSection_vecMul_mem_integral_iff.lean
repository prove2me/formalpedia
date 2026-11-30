-- Prove2me | Theorems.hex_46.hex_3f.Thm_GroundTheory_Automorphic_GodementSection_vecMul_mem_integral_iff
-- name    : GroundTheory.Automorphic.GodementSection.vecMul_mem_integral_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T10:24:28.884525+00:00
-- url     : https://prove2.me/theorems/463fdb16-89d4-59b2-b050-a08207e9a714
-- title:
--   Godement Section: vec Mul mem integral iff
-- statement:
--   The Godement Section construction uses the vec Mul mem integral iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GodementSectionUnramified.lean#L51-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GodementSectionUnramified.lean#L51-L73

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

theorem GroundTheory.Automorphic.GodementSection.vecMul_mem_integral_iff {k : GL (Fin 2) (FiniteAdeleRing (𝓞 K) K)}
    (hk : k ∈ AdelicGLn.integralFiniteGL K 2) (b : FiniteAdeleRing (𝓞 K) K) :
    (∀ j, (![0, b] ᵥ* (k : Matrix (Fin 2) (Fin 2) (FiniteAdeleRing (𝓞 K) K))) j ∈
      integralFiniteAdeles (𝓞 K) K) ↔ b ∈ integralFiniteAdeles (𝓞 K) K := by sorry
