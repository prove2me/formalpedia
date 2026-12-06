-- Prove2me | Theorems.hex_36.hex_0b.Thm_UpperTheory_exists_qdet_eq_pow_add_sum_coeff_mem_span
-- name    : UpperTheory.exists_qdet_eq_pow_add_sum_coeff_mem_span
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T06:25:54.303247+00:00
-- url     : https://prove2.me/theorems/360b0709-a96f-5f80-a80b-1dabcea81b3c
-- title:
--   Upper Theory: exists qdet eq pow add sum coeff mem span
-- statement:
--   The Upper Theory construction uses the exists qdet eq pow add sum coeff mem span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/ExistsQdetEqPowAddSumCoeffMemSpan.lean#L71-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/ExistsQdetEqPowAddSumCoeffMemSpan.lean#L71-L153

import Mathlib
import Definitions.hex_59.hex_76.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ULieDefs
import Definitions.hex_33.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_QdetTopThreeOrders
import Definitions.hex_b8.hex_b1.Def_Development_AutomorphicArithmetic_DivisorFrames_ExistsQdetEqPowAddSumCoeffMemSpan
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ULie
open scoped TensorProduct

theorem UpperTheory.exists_qdet_eq_pow_add_sum_coeff_mem_span :
    ∀ (A : Type) [Ring A] [Algebra ℂ A] (n : ℕ) (X : Fin n → Fin n → A), ∃ c : ℕ → A, (∀ k, c k ∈ Submodule.span ℂ (Set.range (Formalism.REAL.qdet X))) ∧ ∀ u : ℂ, Formalism.REAL.qdet X u = algebraMap ℂ A (u ^ n) + ∑ k ∈ Finset.range n, u ^ k • c k := by sorry
