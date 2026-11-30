-- Prove2me | Theorems.hex_12.hex_09.Thm_GroundTheory_Automorphic_GodementJacquet_integral_inducedIntegrand_mul
-- name    : GroundTheory.Automorphic.GodementJacquet.integral_inducedIntegrand_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T09:02:06.864509+00:00
-- url     : https://prove2.me/theorems/1209bf18-1e09-5667-8013-4fdc1169a84b
-- title:
--   Godement Jacquet: integral induced Integrand mul
-- statement:
--   The Godement Jacquet construction uses the integral induced Integrand mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJInducedZeta.lean#L326-L346
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJInducedZeta.lean#L326-L346

import Mathlib
import Definitions.hex_35.hex_e9.Def_GroundTheory_AutomorphicForms_GL2_GJParabolicFubini
import Definitions.hex_54.hex_e0.Def_GroundTheory_AutomorphicForms_GL2_GJLeviZeta
import Definitions.hex_9f.hex_93.Def_GroundTheory_AutomorphicForms_HaarCosets
import Definitions.hex_9f.hex_9f.Def_GroundTheory_AutomorphicForms_GL2_GJInducedZeta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open Matrix GLnLocal Parabolic Iwasawa Measures MeasureTheory Polynomial ValuativeRel Topology
open scoped NNReal ENNReal Pointwise
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
variable {α : Type*} [LinearOrder α] {β : Fin n → α}
  {W : Type*} [AddCommGroup W] [Module ℂ W] {σ : Representation ℂ (levi F n β) W}
variable [MeasurableSpace F] [BorelSpace F]

theorem GroundTheory.Automorphic.GodementJacquet.integral_inducedIntegrand_mul (μ𝔪 : Measure (LeviIndex n β → F))
    (μ𝔫 : Measure (UnipotentIndex n β → F)) [μ𝔪.IsAddHaarMeasure] [μ𝔫.IsAddHaarMeasure]
    [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)]
    {Φ : Matrix (Fin n) (Fin n) F → ℂ}
    {φ : GL (Fin n) F → W} (hφ : φ ∈ parabolicIndSpace F n β σ) (ℓ : Module.Dual ℂ W) (s : ℂ)
    {y : GL (Fin n) F} (hy : y ∈ integralGL F n)
    (hint : Integrable (fun p : blockUpper F n β => inducedIntegrand Φ φ ℓ s ((p : GL (Fin n) F) * y))
      (haarParabolic (parabolicMeasure β μ𝔪 μ𝔫))) :
    ∫ p, inducedIntegrand Φ φ ℓ s ((p : GL (Fin n) F) * y)
        ∂(haarParabolic (parabolicMeasure β μ𝔪 μ𝔫)) =
      ∫ m, leviIntegrand σ (leviRatio β * leviSqrtModular β)
          (fun X => ∫ u, Φ ((X + unipMatrix F u) * (y : Matrix (Fin n) (Fin n) F)) ∂μ𝔫)
          (φ y) ℓ s m ∂(haarLevi β μ𝔪) := by sorry
