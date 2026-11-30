-- Prove2me | Theorems.hex_23.hex_87.Thm_GroundTheory_Automorphic_GodementJacquet_IsSchwartzBruhat_exists_eq_zero_of_small
-- name    : GroundTheory.Automorphic.GodementJacquet.IsSchwartzBruhat.exists_eq_zero_of_small
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T15:22:21.65002+00:00
-- url     : https://prove2.me/theorems/2387ff39-653a-55cd-a5f8-083f92f4e9b3
-- title:
--   Is Schwartz Bruhat: exists eq zero of small
-- statement:
--   The Is Schwartz Bruhat construction uses the exists eq zero of small property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFEBlockConv.lean#L355-L373
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFEBlockConv.lean#L355-L373

import Mathlib
import Definitions.hex_9d.hex_42.Def_GroundTheory_AutomorphicForms_GL2_IsAddHaarMeasureMatrixMeasureFinSq
import Definitions.hex_9d.hex_43.Def_GroundTheory_AutomorphicForms_GL2_GJFEBlockConv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open GLnLocal MeasureTheory Measure Polynomial ValuativeRel
open scoped NNReal ENNReal
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {m : ℕ}
variable [MeasurableSpace (GL (Fin m) F)] [BorelSpace (GL (Fin m) F)] [NeZero m] {α : ℂ}
  {c : GL (Fin m) F → ℂ}

theorem GroundTheory.Automorphic.GodementJacquet.IsSchwartzBruhat.exists_eq_zero_of_small {Φ : Matrix (Fin m) (Fin m) F → ℂ}
    (hΦ : IsSchwartzBruhat Φ) (B : ℕ) :
    ∃ J : ℤ, ∀ j ≥ J, ∀ g : GL (Fin m) F,
      (∀ i l, (g : Matrix (Fin m) (Fin m) F) i l ∈ LocalField.valBall F (-(B : ℤ))) →
      Φ ((centralUnif F m ^ j * g : GL (Fin m) F) : Matrix (Fin m) (Fin m) F) = Φ 0 := by sorry
