-- Prove2me | Theorems.hex_10.hex_24.Thm_GlobalTheory_UPel_HT_RealRepBij_span_range_eq_top
-- name    : GlobalTheory.UPel.HT.RealRepBij.span_range_eq_top
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:29:15.674132+00:00
-- url     : https://prove2.me/theorems/1024aa1c-a5ff-521b-8d7b-6522621e6922
-- title:
--   Real Rep Bij: span range eq top
-- statement:
--   The Real Rep Bij construction uses the span range eq top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EmbOverSumInjective.lean#L15-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EmbOverSumInjective.lean#L15-L52

import Mathlib
import Definitions.hex_ae.hex_a2.Def_GroundTheory_Brauer_TensorSimple
import Definitions.hex_eb.hex_25.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PlacesOverU
import Definitions.hex_03.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealRepTmul
import Definitions.hex_2e.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EmbOverSumInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.UPel.HT
open scoped TensorProduct ComplexConjugate
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT GlobalTheory.UPel.HT.RealRepBij

theorem GlobalTheory.UPel.HT.RealRepBij.span_range_eq_top {F B : Type} [Field F] [Ring B] [Algebra F B] [Algebra.IsCentral F B]
    [IsSimpleRing B] [FiniteDimensional F B] {n : ℕ} (σ : F →+* ℂ)
    (f : B →+* Matrix (Fin n) (Fin n) ℂ) (hdim : Module.finrank F B = n ^ 2)
    (hf : ∀ a, f (algebraMap F B a) = Matrix.scalar (Fin n) (σ a)) :
    Submodule.span ℂ (Set.range f) = ⊤ := by sorry
