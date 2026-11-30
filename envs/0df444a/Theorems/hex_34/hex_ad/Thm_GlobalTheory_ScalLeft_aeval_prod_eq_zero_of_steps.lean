-- Prove2me | Theorems.hex_34.hex_ad.Thm_GlobalTheory_ScalLeft_aeval_prod_eq_zero_of_steps
-- name    : GlobalTheory.ScalLeft.aeval_prod_eq_zero_of_steps
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T01:45:35.886071+00:00
-- url     : https://prove2.me/theorems/34add1d8-b011-5a90-b85d-d212b1fac728
-- title:
--   Scal Left: aeval prod eq zero of steps
-- statement:
--   The Scal Left construction uses the aeval prod eq zero of steps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JacquetCharacteristicPolynomialLeft.lean#L64-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JacquetCharacteristicPolynomialLeft.lean#L64-L74

import Mathlib
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_97.hex_41.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BernsteinUnitaryProductIrreducible
import Definitions.hex_f3.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacquetCharacteristicPolynomialLeft
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL Matrix
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.ScalLeft

theorem GlobalTheory.ScalLeft.aeval_prod_eq_zero_of_steps {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (z : G) {N : ℕ} (S : Fin (N + 1) → Subrepresentation ρ)
    (h0 : S 0 = ⊥) (hN : S (Fin.last N) = ⊤) (c : Fin N → ℂ)
    (hc : ∀ t : Fin N, ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W) (σ : Representation ℂ G W),
      Nonempty ((subQuot (S t.succ) (S t.castSucc)).Equiv σ) ∧ ∀ x, σ z x = c t • x) :
    Polynomial.aeval (ρ z) (∏ t, (Polynomial.X - Polynomial.C (c t))) = 0 := by sorry
