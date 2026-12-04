-- Prove2me | Theorems.hex_1f.hex_f3.Thm_GroundTheory_Automorphic_GJGlobal_Twist_tensor_comp_twistCoord
-- name    : GroundTheory.Automorphic.GJGlobal.Twist.tensor_comp_twistCoord
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T20:44:33.46925+00:00
-- url     : https://prove2.me/theorems/1ff3b6a1-8536-537e-aa6c-7b8cdf532940
-- title:
--   Twist: tensor comp twist Coord
-- statement:
--   The Twist construction uses the tensor comp twist Coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalPoisson.lean#L262-L272
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalPoisson.lean#L262-L272

import Mathlib
import Definitions.hex_a1.hex_81.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalModulus
import Definitions.hex_d3.hex_53.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixSchwartz
import Definitions.hex_6f.hex_e9.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalPoisson
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GJGlobal
open NumberField NumberField.mixedEmbedding IsDedekindDomain MeasureTheory Measure Matrix
  GroundTheory.Global GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.GJMatrix
  GroundTheory.Automorphic.GJGlobal.Modulus
open scoped NumberField.AdeleRing ENNReal NNReal SchwartzMap Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 1000
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
open GroundTheory.Automorphic.GJGlobal.Twist

theorem GroundTheory.Automorphic.GJGlobal.Twist.tensor_comp_twistCoord (φ : 𝓢(Fin n × Fin n → mixedSpace K, ℂ))
    (g : (Fin n × Fin n → FiniteAdeleRing (𝓞 K) K) → ℂ) (a b : GL (Fin n) 𝔸[K]) :
    schwartzBruhatTensorPi φ g ∘ twistCoord (a : Matrix (Fin n) (Fin n) 𝔸[K])
        (b : Matrix (Fin n) (Fin n) 𝔸[K]) =
      schwartzBruhatTensorPi (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (twistInf a b) φ)
        (g ∘ twistFin a b) := by sorry
