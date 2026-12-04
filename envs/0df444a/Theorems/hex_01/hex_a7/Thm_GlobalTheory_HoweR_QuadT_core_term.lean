-- Prove2me | Theorems.hex_01.hex_a7.Thm_GlobalTheory_HoweR_QuadT_core_term
-- name    : GlobalTheory.HoweR.QuadT.core_term
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T03:17:39.441629+00:00
-- url     : https://prove2.me/theorems/01a7434d-0c4c-55f7-83e8-ecdcdd590d64
-- title:
--   Quad T: core term
-- statement:
--   The Quad T construction uses the core term property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NegTransposeFockSecondActionQuadraticModCoinvari.lean#L17-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NegTransposeFockSecondActionQuadraticModCoinvari.lean#L17-L28

import Mathlib
import Definitions.hex_b6.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ActAtApply
import Definitions.hex_1c.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CasimirFockAct1SubCasimirFockAct2
import Definitions.hex_49.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NegTransposeFockSecondActionQuadraticModCoinvari
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open Formalism.BasicNotions.TH GlobalTheory.FockAlg GlobalTheory.RealLift GlobalTheory.HoweR
noncomputable section
open GlobalTheory GlobalTheory.HoweR GlobalTheory.HoweR.QuadT
variable {A ι κ : Type} [Ring A] [Algebra ℂ A] [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  (u l : ι → κ → A)

theorem GlobalTheory.HoweR.QuadT.core_term (h : ∀ b c e, l b c * u b e = u b e * l b c + if c = e then 1 else 0)
    (hll : ∀ a c b e, l a c * l b e = l b e * l a c) (a b : ι) (i j k : κ) :
    u a k * l a i * (u b j * l b k) =
      u a k * l b k * (l a i * u b j) - if k = j then u a k * l a i else 0 := by sorry
