-- Prove2me | Theorems.hex_44.hex_54.Thm_CompanionTheory_ThKR_one_mem_minPar
-- name    : CompanionTheory.ThKR.one_mem_minPar
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T10:22:43.018866+00:00
-- url     : https://prove2.me/theorems/4454a31b-8d3c-5d5f-a52d-d13d3274f867
-- title:
--   Th KR: one mem min Par
-- statement:
--   The Th KR construction uses the one mem min Par property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/ThickeningEstimates/LieGroupReduction/SiegelCore.lean#L52-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/ThickeningEstimates/LieGroupReduction/SiegelCore.lean#L52-L53

import Definitions.hex_17.hex_9d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsSmoothModerateOfIsAutFunSm_10e9c0855567bdca
import Definitions.hex_47.hex_8e.Def_CompanionTheory_ThickeningEstimates_LieGroupReduction_SiegelCore
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU
open Formalism.UG (cT)
open scoped TensorProduct NNReal ENNReal
open CompanionTheory CompanionTheory.ThKR
open GlobalTheory.SiegelSet
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) {r : ℕ}

theorem CompanionTheory.ThKR.one_mem_minPar (X : Matrix (Fin n) (Fin r) E) : (1 : GAd σ J) ∈ minPar σ J X := by sorry
