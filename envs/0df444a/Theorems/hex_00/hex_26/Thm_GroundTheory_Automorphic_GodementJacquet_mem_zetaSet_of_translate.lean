-- Prove2me | Theorems.hex_00.hex_26.Thm_GroundTheory_Automorphic_GodementJacquet_mem_zetaSet_of_translate
-- name    : GroundTheory.Automorphic.GodementJacquet.mem_zetaSet_of_translate
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T09:17:20.136388+00:00
-- url     : https://prove2.me/theorems/0026c38e-a015-5f63-a386-d9bb0e879a52
-- title:
--   Godement Jacquet: mem zeta Set of translate
-- statement:
--   The Godement Jacquet construction uses the mem zeta Set of translate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJLocalZeta.lean#L168-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJLocalZeta.lean#L168-L179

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

theorem GroundTheory.Automorphic.GodementJacquet.mem_zetaSet_of_translate (μ : Measure (GL (Fin n) F)) [μ.IsHaarMeasure] {R R' : RatFunc ℂ}
    (hR : R ∈ zetaSet π μ) (a : GL (Fin n) F)
    (hR' : ∃ s₁ : ℝ, ∀ s : ℂ, s₁ < s.re → R'.eval (RingHom.id ℂ) (qs F s) =
      detPow a (s + ((n : ℂ) - 1) / 2) * R.eval (RingHom.id ℂ) (qs F s)) :
    R' ∈ zetaSet π μ := by sorry
