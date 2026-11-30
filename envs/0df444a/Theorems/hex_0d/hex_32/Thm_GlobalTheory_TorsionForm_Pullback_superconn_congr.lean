-- Prove2me | Theorems.hex_0d.hex_32.Thm_GlobalTheory_TorsionForm_Pullback_superconn_congr
-- name    : GlobalTheory.TorsionForm.Pullback.superconn_congr
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:41:06.558809+00:00
-- url     : https://prove2.me/theorems/0d32d3b0-f992-4d4d-bea3-603ece5a3492
-- title:
--   Pullback: superconn congr
-- statement:
--   The Pullback construction uses the superconn congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DbarAddVectorScalar.lean#L191-L193
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DbarAddVectorScalar.lean#L191-L193

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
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
open Matrix Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Pullback
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g n : ℕ}
variable (τ : E → Matrix (Fin g) (Fin g) ℂ) (h : Pt E g → ℝ)
variable (s : Pt E g → Ext (n + n + g)) (Q : Pt E g)

theorem GlobalTheory.TorsionForm.Pullback.superconn_congr (β : Fin n → E) (u : ℝ) {s t : Pt E g → Ext (n + n + g)} {P : Pt E g}
    (hst : s =ᶠ[𝓝 P] t) : superconn τ h β u s P = superconn τ h β u t P := by sorry
