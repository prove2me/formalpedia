-- Prove2me | Theorems.hex_26.hex_e4.Thm_GlobalTheory_QuantumMinorCharts_prod_adj
-- name    : GlobalTheory.QuantumMinorCharts.prod_adj
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-05T20:46:33.989353+00:00
-- url     : https://prove2.me/theorems/26e48c38-8b41-5ba6-993a-9b2d1ac1e470
-- title:
--   Quantum Minor Charts: prod adj
-- statement:
--   The Quantum Minor Charts construction uses the prod adj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CommuteOfMemZalg.lean#L47-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CommuteOfMemZalg.lean#L47-L75

import Mathlib
import Definitions.hex_27.hex_33.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CoreFinite
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_7c.hex_fc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LanglandsSquareIntegrable_df33a606a46bb65f
import Definitions.hex_b9.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommuteOfMemZalg
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.QuantumMinorCharts
open Equiv Formalism.REAL
variable {A : Type} [Ring A]

theorem GlobalTheory.QuantumMinorCharts.prod_adj : ∀ {n : ℕ} (k : Fin n) (f₁ f₂ f₃ f₄ : Fin (n + 1) → A),
    (∀ i, i ≠ k.castSucc → i ≠ k.succ → f₂ i = f₁ i ∧ f₃ i = f₁ i ∧ f₄ i = f₁ i) →
    f₁ k.castSucc * f₁ k.succ + f₂ k.castSucc * f₂ k.succ
      - (f₃ k.castSucc * f₃ k.succ + f₄ k.castSucc * f₄ k.succ) = 0 →
    (List.ofFn f₁).prod + (List.ofFn f₂).prod - ((List.ofFn f₃).prod + (List.ofFn f₄).prod) = 0
  := by sorry
