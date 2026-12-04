-- Prove2me | Theorems.hex_45.hex_9e.Thm_PositivityTheory_ThKR_one_mem_leviMin
-- name    : PositivityTheory.ThKR.one_mem_leviMin
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T12:17:15.569482+00:00
-- url     : https://prove2.me/theorems/459e4a1a-0d6b-5e25-a4df-28a5e3debcdc
-- title:
--   Th KR: one mem levi Min
-- statement:
--   The Th KR construction uses the one mem levi Min property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/SiegelCore.lean#L55-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/SiegelCore.lean#L55-L56

import Definitions.hex_17.hex_9d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsSmoothModerateOfIsAutFunSm_10e9c0855567bdca
import Definitions.hex_27.hex_62.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelCore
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
open PositivityTheory PositivityTheory.ThKR
open GlobalTheory.SiegelSet
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) {r : ℕ}

theorem PositivityTheory.ThKR.one_mem_leviMin (X Y : Matrix (Fin n) (Fin r) E) : (1 : GAd σ J) ∈ leviMin σ J X Y := by sorry
