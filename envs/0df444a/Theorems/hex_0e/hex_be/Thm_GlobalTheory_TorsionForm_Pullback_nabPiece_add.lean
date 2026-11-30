-- Prove2me | Theorems.hex_0e.hex_be.Thm_GlobalTheory_TorsionForm_Pullback_nabPiece_add
-- name    : GlobalTheory.TorsionForm.Pullback.nabPiece_add
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:30:30.549566+00:00
-- url     : https://prove2.me/theorems/0ebe1567-deb0-4f61-afc8-d141b044efe2
-- title:
--   Pullback: nab Piece add
-- statement:
--   The Pullback construction uses the nab Piece add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DbarAddVectorScalar.lean#L171-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DbarAddVectorScalar.lean#L171-L173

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

theorem GlobalTheory.TorsionForm.Pullback.nabPiece_add (i : Fin n) (v w : E) :
    nabPiece τ h s Q i (v + w) = nabPiece τ h s Q i v + nabPiece τ h s Q i w := by sorry
