-- Prove2me | Theorems.hex_0f.hex_2d.Thm_GlobalTheory_HoweTrivial_sup_ne_top
-- name    : GlobalTheory.HoweTrivial.sup_ne_top
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T02:56:54.032994+00:00
-- url     : https://prove2.me/theorems/0f2da142-52e8-57a2-a8dc-de0d82b1de19
-- title:
--   Howe Trivial: sup ne top
-- statement:
--   The Howe Trivial construction uses the sup ne top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChainBoundedAndSupProper.lean#L23-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChainBoundedAndSupProper.lean#L23-L34

import Mathlib
import Definitions.hex_f3.hex_6b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HoweDualityUnitary_04890ad4cb16f96d
import Definitions.hex_49.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChainBoundedAndSupProper
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.WeilM
open scoped TensorProduct
open GlobalTheory GlobalTheory.HoweTrivial

theorem GlobalTheory.HoweTrivial.sup_ne_top {H T : Type} [Group H] [AddCommGroup T] [Module ℂ T] (Θ : Representation ℂ H T)
    (h : IsFiniteLength (MonoidAlgebra ℂ H) Θ.asModule)
    (hc : ∀ N N' : Subrepresentation Θ, IsCoatom N → IsCoatom N' → N = N')
    (A B : Subrepresentation Θ) (hA : A ≠ ⊤) (hB : B ≠ ⊤) : A ⊔ B ≠ ⊤ := by sorry
