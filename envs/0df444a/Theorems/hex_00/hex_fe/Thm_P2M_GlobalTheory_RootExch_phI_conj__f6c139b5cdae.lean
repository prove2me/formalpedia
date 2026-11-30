-- Prove2me | Theorems.hex_00.hex_fe.Thm_P2M_GlobalTheory_RootExch_phI_conj__f6c139b5cdae
-- name    : P2M_GlobalTheory_RootExch_phI_conj__f6c139b5cdae
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T22:50:23.357961+00:00
-- url     : https://prove2.me/theorems/00fedc82-fe2c-51df-b7c8-e7ac54c3a3bc
-- title:
--   P2 M Global Theory Root Exch ph I conj  f6c139b5cdae: P2 M Global Theory Root Exch ph I conj  f6c139b5cdae
-- statement:
--   The P2 M Global Theory Root Exch ph I conj  f6c139b5cdae construction uses the P2 M Global Theory Root Exch ph I conj  f6c139b5cdae property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/PhIUnionTrans.lean#L322-L328
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/PhIUnionTrans.lean#L322-L328

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_b9.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PatternGroupSubgroupOrderCharacterStatement
import Definitions.hex_77.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotypicTraceEqOfOneDoubleCosetStatement
import Definitions.hex_6f.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PhIUnionTrans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.RootExch
variable {g : ℕ} [Fact g.Prime] {N : ℕ}
variable {k s i : ℕ}

theorem P2M_GlobalTheory_RootExch_phI_conj__f6c139b5cdae (h1 : 1 ≤ i) (hs : i ≤ s) {p q : Fin N} (hp : (p : ℕ) = i - 1)
    (hq : (i < s ∧ (q : ℕ) = i) ∨ (i = s ∧ (q : ℕ) = s + k)) (w : Fin N) (hw : IsW k s w) (x y : Fin N)
    (h : x = w ∨ (phI k s i x w ∨ phI k s (i - 1) x w)) (h' : q = y ∨ (phI k s i q y ∨ phI k s (i - 1) q y)) :
    phI k s (i - 1) x y ∧ (eeI k s x y → x = p ∧ y = q) := by sorry

alias «GlobalTheory».«RootExch».«phI_conj₂» := P2M_GlobalTheory_RootExch_phI_conj__f6c139b5cdae
