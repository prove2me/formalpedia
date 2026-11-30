-- Prove2me | Theorems.hex_00.hex_82.Thm_GlobalTheory_exists_nat_finprod_nnnorm_eq_inv
-- name    : GlobalTheory.exists_nat_finprod_nnnorm_eq_inv
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:13:11.441502+00:00
-- url     : https://prove2.me/theorems/008207e9-e46f-5d60-8875-ab87fdc836f1
-- title:
--   Global Theory: exists nat finprod nnnorm eq inv
-- statement:
--   The Global Theory construction uses the exists nat finprod nnnorm eq inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteAdeleNormProductInteger.lean#L52-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteAdeleNormProductInteger.lean#L52-L74

import Mathlib
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing
import Definitions.hex_5d.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteAdeleNormProductInteger
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.Doubling
open GlobalTheory
open LocalNormProd

theorem GlobalTheory.exists_nat_finprod_nnnorm_eq_inv :
    ∀ (F : Type) [Field F] [NumberField F] (c : ∀ v : HeightOneSpectrum (𝓞 F), Fv F v), (∀ v, c v ≠ 0) → (∀ v, ‖c v‖₊ ≤ 1) →
    (Function.mulSupport fun v => ‖c v‖₊).Finite →
    ∃ m : ℕ, 0 < m ∧ (∏ᶠ v, ‖c v‖₊) = (m : ℝ≥0)⁻¹ ∧ ∀ v, ‖(m : Fv F v)‖₊ ≤ ‖c v‖₊ := by sorry
