-- Prove2me | Theorems.hex_15.hex_b7.Thm_GlobalTheory_Harm_exists_linearIndependent_flag_mem
-- name    : GlobalTheory.Harm.exists_linearIndependent_flag_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T21:01:56.523527+00:00
-- url     : https://prove2.me/theorems/15b7565f-d132-49a9-8740-ada5e48628b2
-- title:
--   Harm: exists linear Independent flag mem
-- statement:
--   The Harm construction uses the exists linear Independent flag mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/ExistsMinorProdEqSmulColActBasePoly.lean#L85-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/ExistsMinorProdEqSmulColActBasePoly.lean#L85-L92

import Mathlib
import Definitions.hex_8e.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan
import Definitions.hex_e1.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsMinorProdEqSmulColActBasePoly
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix Module
open GlobalTheory GlobalTheory.Harm
variable {K V V' W ι : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup V']
  [Module K V'] [AddCommGroup W] [Module K W]

theorem GlobalTheory.Harm.exists_linearIndependent_flag_mem {m : ℕ} (U : Submodule K V) (hm : m ≤ finrank K U)
    (v : Fin m → V) (hv : ∀ b, v b ∈ U) :
    ∃ w : Fin m → V, LinearIndependent K w ∧ (∀ a, w a ∈ U) ∧
      ∀ b, v b ∈ Submodule.span K (w '' Set.Iic b) := by sorry
