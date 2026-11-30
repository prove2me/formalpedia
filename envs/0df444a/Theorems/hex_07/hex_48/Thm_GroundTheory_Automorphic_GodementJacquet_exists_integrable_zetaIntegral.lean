-- Prove2me | Theorems.hex_07.hex_48.Thm_GroundTheory_Automorphic_GodementJacquet_exists_integrable_zetaIntegral
-- name    : GroundTheory.Automorphic.GodementJacquet.exists_integrable_zetaIntegral
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:20:43.905703+00:00
-- url     : https://prove2.me/theorems/07484410-032a-52a8-aaa7-af4221b4f7a5
-- title:
--   Godement Jacquet: exists integrable zeta Integral
-- statement:
--   The Godement Jacquet construction uses the exists integrable zeta Integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJLocalZeta.lean#L137-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJLocalZeta.lean#L137-L144

import Mathlib
import Definitions.hex_db.hex_ae.Def_GroundTheory_AutomorphicForms_GL2_GJLaurentIdeal
import Definitions.hex_34.hex_fb.Def_GroundTheory_AutomorphicForms_GL2_GJZetaCore
import Definitions.hex_12.hex_1f.Def_GroundTheory_AutomorphicForms_GL2_GJLocalZeta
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
open Matrix GLnLocal Parabolic MeasureTheory Polynomial
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)]
  {V : Type*} [AddCommGroup V] [Module ℂ V]
variable {π : Representation ℂ (GL (Fin n) F) V}

theorem GroundTheory.Automorphic.GodementJacquet.exists_integrable_zetaIntegral [π.IsIrreducible] (hπ : IsAdmissible π)
    (μ : Measure (GL (Fin n) F)) [μ.IsHaarMeasure] :
    ∃ s₀ : ℝ, ∀ Φ : Matrix (Fin n) (Fin n) F → ℂ, IsSchwartzBruhat Φ → ∀ (v : V) (ℓ : Module.Dual ℂ V),
      ℓ ∈ smoothVectors (Representation.dual π) → ∀ s : ℂ, s₀ < s.re →
        Integrable (fun g : GL (Fin n) F => Φ (g : Matrix (Fin n) (Fin n) F) * matrixCoeff π v ℓ g *
          detPow g (s + ((n : ℂ) - 1) / 2)) μ := by sorry
