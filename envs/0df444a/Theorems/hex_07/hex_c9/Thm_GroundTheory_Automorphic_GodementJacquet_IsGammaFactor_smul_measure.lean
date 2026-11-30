-- Prove2me | Theorems.hex_07.hex_c9.Thm_GroundTheory_Automorphic_GodementJacquet_IsGammaFactor_smul_measure
-- name    : GroundTheory.Automorphic.GodementJacquet.IsGammaFactor.smul_measure
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T15:21:51.666619+00:00
-- url     : https://prove2.me/theorems/07c991fa-69dd-5bca-b6bf-5251fe073bf4
-- title:
--   Is Gamma Factor: smul measure
-- statement:
--   The Is Gamma Factor construction uses the smul measure property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJLocalFEGamma.lean#L33-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJLocalFEGamma.lean#L33-L40

import Mathlib
import Definitions.hex_4f.hex_68.Def_GroundTheory_AutomorphicForms_GL2_GJLocalFECoeff
import Definitions.hex_1d.hex_13.Def_GroundTheory_AutomorphicForms_WhittakerCriterion
import Definitions.hex_16.hex_a6.Def_GroundTheory_AutomorphicForms_GL2_GJLocalFEGamma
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
omit [BorelSpace (GL (Fin n) F)]

theorem GroundTheory.Automorphic.GodementJacquet.IsGammaFactor.smul_measure {μ : Measure (GL (Fin n) F)} {ψ : AddChar F Circle}
    {γ : RatFunc ℂ} (h : IsGammaFactor F π μ ψ γ) (c : ℝ≥0) : IsGammaFactor F π (c • μ) ψ γ := by sorry
