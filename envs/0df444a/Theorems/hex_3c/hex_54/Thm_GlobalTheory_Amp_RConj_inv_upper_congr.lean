-- Prove2me | Theorems.hex_3c.hex_54.Thm_GlobalTheory_Amp_RConj_inv_upper_congr
-- name    : GlobalTheory.Amp.RConj.inv_upper_congr
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T21:27:44.833203+00:00
-- url     : https://prove2.me/theorems/3c54c808-82d6-43c0-9c4b-f65218331f2d
-- title:
--   RConj: inv upper congr
-- statement:
--   The RConj construction uses the inv upper congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MapConjLebesgueCommonStabilizerNormalForm.lean#L126-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MapConjLebesgueCommonStabilizerNormalForm.lean#L126-L151

import Mathlib
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_6a.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicLeviEmbeddingHomomorphismProperties
import Definitions.hex_68.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicStabilizerRadicalStructure
import Definitions.hex_c6.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ContinuousUpperOff
import Definitions.hex_0a.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MapConjLebesgueCommonStabilizerNormalForm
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
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.RConj
open GlobalTheory.Amp.Rad GlobalTheory.Amp.USplit
variable {k r : ℕ}

theorem GlobalTheory.Amp.RConj.inv_upper_congr (x y : UT r → ℂ) (n : ℕ)
    (hxy : ∀ a b : Fin r, a < b → b.val - a.val < n → upper x a b = upper y a b) :
    ∀ (m : ℕ) (a b : Fin r), a < b → b.val - a.val ≤ m → b.val - a.val ≤ n →
      -(upper x)⁻¹ a b - upper x a b = -(upper y)⁻¹ a b - upper y a b := by sorry
