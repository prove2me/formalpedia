-- Prove2me | Theorems.hex_2e.hex_36.Thm_GlobalTheory_CompactHarm_jointTop_restrict
-- name    : GlobalTheory.CompactHarm.jointTop_restrict
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T03:40:20.213873+00:00
-- url     : https://prove2.me/theorems/2e362cc9-bf7c-493e-a059-77de1c3344ab
-- title:
--   Compact Harm: joint Top restrict
-- statement:
--   The Compact Harm construction uses the joint Top restrict property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniqueJointTop.lean#L112-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniqueJointTop.lean#L112-L140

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

theorem GlobalTheory.CompactHarm.jointTop_restrict (hp : p ≤ k) (hq : q ≤ l) (z : Fin k × Fin m → σ)
    (y : Fin l × Fin m → σ) (κ : Fin m → ℂ) (α : Fin k → ℂ) (β : Fin l → ℂ)
    (hα : ∀ c : Fin k, p ≤ c → α c = 0) (hβ : ∀ d : Fin l, q ≤ d → β d = 0)
    (P : MvPolynomial σ ℂ) (hz : ∀ (c : Fin k) i, p ≤ c → z (c, i) ∉ P.vars)
    (hy : ∀ (d : Fin l) i, q ≤ d → y (d, i) ∉ P.vars) :
    JointTop z y κ α β P ↔ JointTop (fun w => z (Fin.castLE hp w.1, w.2))
      (fun w => y (Fin.castLE hq w.1, w.2)) κ (fun c => α (Fin.castLE hp c))
      (fun d => β (Fin.castLE hq d)) P := by sorry
