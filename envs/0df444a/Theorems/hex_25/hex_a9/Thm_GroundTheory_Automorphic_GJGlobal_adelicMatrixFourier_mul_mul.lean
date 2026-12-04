-- Prove2me | Theorems.hex_25.hex_a9.Thm_GroundTheory_Automorphic_GJGlobal_adelicMatrixFourier_mul_mul
-- name    : GroundTheory.Automorphic.GJGlobal.adelicMatrixFourier_mul_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T22:53:16.059153+00:00
-- url     : https://prove2.me/theorems/25a9cdf5-c818-5caa-a05c-c08c1a4f0acd
-- title:
--   GJGlobal: adelic Matrix Fourier mul mul
-- statement:
--   The GJGlobal construction uses the adelic Matrix Fourier mul mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalPoisson.lean#L303-L327
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalPoisson.lean#L303-L327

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
open Twist

theorem GroundTheory.Automorphic.GJGlobal.adelicMatrixFourier_mul_mul (Φ : Matrix (Fin n) (Fin n) 𝔸[K] → ℂ) (a b : GL (Fin n) 𝔸[K])
    (y : Matrix (Fin n) (Fin n) 𝔸[K]) :
    adelicMatrixFourier K
        (fun x => Φ ((a : Matrix (Fin n) (Fin n) 𝔸[K]) * x * (b : Matrix (Fin n) (Fin n) 𝔸[K]))) y =
      ((((detModule K n a : ℝ) * (detModule K n b : ℝ)) ^ n)⁻¹ : ℂ) *
        adelicMatrixFourier K Φ (((b⁻¹ : GL (Fin n) 𝔸[K]) : Matrix (Fin n) (Fin n) 𝔸[K]) * y *
          ((a⁻¹ : GL (Fin n) 𝔸[K]) : Matrix (Fin n) (Fin n) 𝔸[K])) := by sorry
