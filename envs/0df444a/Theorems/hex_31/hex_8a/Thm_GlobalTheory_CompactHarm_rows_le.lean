-- Prove2me | Theorems.hex_31.hex_8a.Thm_GlobalTheory_CompactHarm_rows_le
-- name    : GlobalTheory.CompactHarm.rows_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T03:36:14.091797+00:00
-- url     : https://prove2.me/theorems/318a4f2e-03ea-43f7-b319-081700f2b975
-- title:
--   Compact Harm: rows le
-- statement:
--   The Compact Harm construction uses the rows le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniqueJointTop.lean#L270-L281
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniqueJointTop.lean#L270-L281

import Mathlib
import Definitions.hex_26.hex_99.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_RowHighestLeSpanColWordComplex
import Definitions.hex_f9.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueJointTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.Capelli GlobalTheory.Harm GlobalTheory.Harm.HighestUnique
open GlobalTheory GlobalTheory.CompactHarm
variable {σ τ : Type} {k l m p q : ℕ}

theorem GlobalTheory.CompactHarm.rows_le [DecidableEq σ] (z : Fin p × Fin m → σ) (hz : Function.Injective z)
    {P : MvPolynomial σ ℂ} (hP : P ≠ 0) (a : Fin p → ℕ) (ha : ∀ c, 0 < a c)
    (hrz : ∀ i, ∀ s ∈ P.support, ∑ k, s (z (i, k)) = a i)
    (hiz : ∀ i j : Fin p, i < j → ∀ t : ℂ,
      bind₁ (fun s => X s + ∑ k, if s = z (j, k) then C t * X (z (i, k)) else 0) P = P) :
    p ≤ m := by sorry
