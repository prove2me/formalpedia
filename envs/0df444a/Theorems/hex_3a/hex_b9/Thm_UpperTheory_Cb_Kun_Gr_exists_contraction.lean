-- Prove2me | Theorems.hex_3a.hex_b9.Thm_UpperTheory_Cb_Kun_Gr_exists_contraction
-- name    : UpperTheory.Cb.Kun.Gr.exists_contraction
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:32:08.144346+00:00
-- url     : https://prove2.me/theorems/3ab92228-e0ed-5cd1-9600-d839f8c492ff
-- title:
--   Gr: exists contraction
-- statement:
--   The Gr construction uses the exists contraction property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/BicechCohomologyKunnethDecomposition.lean#L68-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/BicechCohomologyKunnethDecomposition.lean#L68-L119

import Mathlib
import Definitions.hex_f5.hex_68.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BicechC
import Definitions.hex_28.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechAndTotalDifferentialAdditiveSquareZero
import Definitions.hex_b6.hex_b2.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_BicechCohomologyKunnethDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory.PD
open scoped TensorProduct
open UpperTheory UpperTheory.Cb UpperTheory.Cb.Kun
variable {k : Type} [Field k] {V W : Type} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
open UpperTheory.Cb.Kun.Gr
variable (G : Gr k V)

theorem UpperTheory.Cb.Kun.Gr.exists_contraction : ∃ e h : V →ₗ[k] V,
    (∀ a, G.d (e a) = 0) ∧ (∀ a, e (G.d a) = 0) ∧ (∀ a, G.d (h a) + h (G.d a) + e a = a) ∧
    (∀ c a, h (G.π (c + 1) a) = G.π c (h a)) ∧ (∀ c a, e (G.π c a) = G.π c (e a)) := by sorry
