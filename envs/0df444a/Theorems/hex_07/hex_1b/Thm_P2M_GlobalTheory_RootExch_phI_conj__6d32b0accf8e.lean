-- Prove2me | Theorems.hex_07.hex_1b.Thm_P2M_GlobalTheory_RootExch_phI_conj__6d32b0accf8e
-- name    : P2M_GlobalTheory_RootExch_phI_conj__6d32b0accf8e
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T03:42:07.750757+00:00
-- url     : https://prove2.me/theorems/071bd916-feb6-46fb-b79a-c83c7272f640
-- title:
--   P2 M Global Theory Root Exch ph I conj  6d32b0accf8e: P2 M Global Theory Root Exch ph I conj  6d32b0accf8e
-- statement:
--   The P2 M Global Theory Root Exch ph I conj  6d32b0accf8e construction uses the P2 M Global Theory Root Exch ph I conj  6d32b0accf8e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/PhIUnionTrans.lean#L314-L320
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/PhIUnionTrans.lean#L314-L320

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

theorem P2M_GlobalTheory_RootExch_phI_conj__6d32b0accf8e (h1 : 1 ≤ i) (hs : i ≤ s) {p q : Fin N} (hp : (p : ℕ) = i - 1)
    (hq : (i < s ∧ (q : ℕ) = i) ∨ (i = s ∧ (q : ℕ) = s + k)) (w : Fin N) (hw : IsW k s w) (x y : Fin N)
    (h : x = p ∨ (phI k s i x p ∨ phI k s (i - 1) x p)) (h' : w = y ∨ (phI k s i w y ∨ phI k s (i - 1) w y)) :
    phI k s i x y ∧ (eeI k s x y → x = p ∧ y = q) := by sorry

alias «GlobalTheory».«RootExch».«phI_conj₁» := P2M_GlobalTheory_RootExch_phI_conj__6d32b0accf8e
