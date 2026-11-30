-- Prove2me | Theorems.hex_2c.hex_ca.Thm_GlobalTheory_CompactHarm_weights_of_jointTop
-- name    : GlobalTheory.CompactHarm.weights_of_jointTop
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T03:35:53.929055+00:00
-- url     : https://prove2.me/theorems/2cca3258-ba57-4e96-8140-35a7e7261e02
-- title:
--   Compact Harm: weights of joint Top
-- statement:
--   The Compact Harm construction uses the weights of joint Top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniqueJointTop.lean#L395-L459
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniqueJointTop.lean#L395-L459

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

theorem GlobalTheory.CompactHarm.weights_of_jointTop (z : Fin k × Fin m → σ) (hz : Function.Injective z)
    (y : Fin l × Fin m → σ) (hy : Function.Injective y) (hzy : ∀ u w, z u ≠ y w)
    (hs : ∀ s, (∃ u, z u = s) ∨ ∃ w, y w = s) (κ : Fin m → ℂ) (α : Fin k → ℂ) (β : Fin l → ℂ)
    {P : MvPolynomial σ ℂ} (hP : P ≠ 0) (hJ : JointTop z y κ α β P) :
    ∃ (a : Fin k → ℕ) (b : Fin l → ℕ) (p q : ℕ), p + q ≤ m ∧ p ≤ k ∧ q ≤ l ∧
      (∀ c, 0 < a c ↔ (c : ℕ) < p) ∧ (∀ d, 0 < b d ↔ (d : ℕ) < q) ∧
      (κ = fun i => (mixedWeight m a b i : ℂ)) ∧ (α = fun c => (a c : ℂ)) ∧
      (β = fun d => (b d : ℂ)) ∧ P.IsHomogeneous (∑ c, a c + ∑ d, b d) := by sorry
