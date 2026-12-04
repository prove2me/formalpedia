-- Prove2me | Theorems.hex_09.hex_61.Thm_GlobalTheory_RowTypeInv_block_mul
-- name    : GlobalTheory.RowTypeInv.block_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T07:24:31.39508+00:00
-- url     : https://prove2.me/theorems/09619fed-d722-5358-a2a0-8bf368408e28
-- title:
--   Row Type Inv: block mul
-- statement:
--   The Row Type Inv construction uses the block mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LambdaCharMulInvEqOne.lean#L33-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LambdaCharMulInvEqOne.lean#L33-L55

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_35.hex_23.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LambdaCharMulInvEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
open GlobalTheory
open GlobalTheory.RowTypeInv
open Formalism.L2.Col.Loc Formalism.L2.Col.LocE
variable {R : Type*} [CommRing R]

theorem GlobalTheory.RowTypeInv.block_mul (n a t : ℕ) (ha : a + t ≤ n) (m m' : ℕ → ℕ → R)
    (hm : ∀ p p', p' < a → a ≤ p → p < n → m p p' = 0)
    (hm' : ∀ p p', p' < a + t → a + t ≤ p → p < n → m' p p' = 0)
    (h : ∀ p < n, ∀ p' < n, ∑ l ∈ Finset.range n, m p l * m' l p' = if p = p' then 1 else 0) :
    (Matrix.of fun s s' : Fin t => m (a + s.1) (a + s'.1)) *
      (Matrix.of fun s s' : Fin t => m' (a + s.1) (a + s'.1)) = 1 := by sorry
