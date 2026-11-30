-- Prove2me | Theorems.hex_1f.hex_c5.Thm_UpperTheory_ConvolutionTheory_L1_mapIso_mem_unipotent
-- name    : UpperTheory.ConvolutionTheory.L1.mapIso_mem_unipotent
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-30T15:26:23.211579+00:00
-- url     : https://prove2.me/theorems/1fc5b0f5-4eb3-55d8-83b4-ee5f9fee1442
-- title:
--   L1: map Iso mem unipotent
-- statement:
--   The L1 construction uses the map Iso mem unipotent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/IntegrableConvolution/SphIso.lean#L38-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/IntegrableConvolution/SphIso.lean#L38-L44

import Mathlib
import Definitions.hex_a8.hex_28.Def_GroundTheory_AutomorphicForms_SatakeNormalized
import Definitions.hex_f4.hex_3f.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_SphIso
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory ValuativeRel
open GroundTheory.Automorphic GroundTheory.Automorphic.GLnLocal GroundTheory.Automorphic.Iwasawa GroundTheory.Automorphic.Spherical
open GroundTheory.Automorphic.HeckeAlgebra
open UpperTheory UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.L1
variable {F F' : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [Field F'] [ValuativeRel F'] [TopologicalSpace F'] [IsNonarchimedeanLocalField F']
variable {n : ℕ}

theorem UpperTheory.ConvolutionTheory.L1.mapIso_mem_unipotent (c : F ≃+* F') {g : GL (Fin n) F} (hg : g ∈ unipotent F n) :
    mapIso c n g ∈ unipotent F' n := by sorry
