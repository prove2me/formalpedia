-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementJacquet.IsGammaFactor.of_isHaarMeasure
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T15:34:12.472664+00:00
-- url     : https://prove2.me/submissions/fa8471fa-9f1e-4be2-a819-40feceb32295

import Mathlib
import Definitions.hex_4f.hex_68.Def_GroundTheory_AutomorphicForms_GL2_GJLocalFECoeff
import Definitions.hex_1d.hex_13.Def_GroundTheory_AutomorphicForms_WhittakerCriterion
import Definitions.hex_16.hex_a6.Def_GroundTheory_AutomorphicForms_GL2_GJLocalFEGamma
import Theorems.hex_07.hex_c9.Thm_GroundTheory_Automorphic_GodementJacquet_IsGammaFactor_smul_measure

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open Matrix GLnLocal Parabolic MeasureTheory Measures GJMatrix Polynomial
open scoped NNReal
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F] {n : ℕ} [MeasurableSpace (GL (Fin n) F)]
  [BorelSpace (GL (Fin n) F)]
universe u
variable {V : Type u} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ (GL (Fin n) F) V}
namespace GroundTheory.Automorphic.GodementJacquet
namespace IsGammaFactor
theorem _root_.solution {μ ν : Measure (GL (Fin n) F)} [μ.IsHaarMeasure]
    [ν.IsHaarMeasure] {ψ : AddChar F Circle} {γ : RatFunc ℂ} (h : IsGammaFactor F π μ ψ γ) :
    IsGammaFactor F π ν ψ γ := by
  rw [Measure.isMulLeftInvariant_eq_smul ν μ]
  exact h.smul_measure _
end IsGammaFactor
end GroundTheory.Automorphic.GodementJacquet
