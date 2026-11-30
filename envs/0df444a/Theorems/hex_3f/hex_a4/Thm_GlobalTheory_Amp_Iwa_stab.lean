-- Prove2me | Theorems.hex_3f.hex_a4.Thm_GlobalTheory_Amp_Iwa_stab
-- name    : GlobalTheory.Amp.Iwa.stab
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T21:15:05.952161+00:00
-- url     : https://prove2.me/theorems/3fa42354-3809-5150-bbba-ffe3d4a0c546
-- title:
--   Iwa: stab
-- statement:
--   The Iwa construction uses the stab property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IwasawaDecompositionIsotropicFlag.lean#L158-L221
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IwasawaDecompositionIsotropicFlag.lean#L158-L221

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_6a.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicLeviEmbeddingHomomorphismProperties
import Definitions.hex_68.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicStabilizerRadicalStructure
import Definitions.hex_e6.hex_20.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IwasawaDecompositionIsotropicFlag
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.Iwa
open Rad
variable {k r : ℕ}

theorem GlobalTheory.Amp.Iwa.stab (p : Mat k r) (hp : p ∈ GG k r) (a : Fin r → ℝ) (ha : ∀ b, 0 < a b)
    (h1 : ∀ (b : Fin r) (i : Fin (2 * r + k + 1)), b.val ≤ i.val → p i (eI k r b) = if i = eI k r b then (a b : ℂ) else 0) :
    ∃ n ∈ Nset k r, ∃ m ∈ UH (Hb k), p = n * uEmb k r (Matrix.diagonal fun b => (a b : ℂ)) * mEmb k r m := by sorry
