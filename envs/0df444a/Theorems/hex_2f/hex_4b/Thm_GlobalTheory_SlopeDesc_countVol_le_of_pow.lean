-- Prove2me | Theorems.hex_2f.hex_4b.Thm_GlobalTheory_SlopeDesc_countVol_le_of_pow
-- name    : GlobalTheory.SlopeDesc.countVol_le_of_pow
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T12:57:20.745745+00:00
-- url     : https://prove2.me/theorems/2f4b4183-77bc-5b61-aacc-ccaab3357859
-- title:
--   Slope Desc: count Vol le of pow
-- statement:
--   The Slope Desc construction uses the count Vol le of pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqZeroOfAlgClosed.lean#L59-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqZeroOfAlgClosed.lean#L59-L67

import Mathlib
import Definitions.hex_42.hex_eb.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_SectionBaseChangeOfBasis
import Definitions.hex_bb.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_IoOverLeftUnique
import Definitions.hex_7d.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TestValueEqConstMulReadingSecZ
import Definitions.hex_96.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecZEqZeroOfGenVal
import Definitions.hex_b7.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemSuppOnIffIdemMulOfNatural
import Definitions.hex_95.hex_43.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FlagComponentFramedPointFrame
import Definitions.hex_ed.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfAlgClosed
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open GlobalTheory GlobalTheory.SlopeDesc
open Filter
open scoped ENNReal
open GlobalTheory.CompHt

theorem GlobalTheory.SlopeDesc.countVol_le_of_pow (D n a : ℕ) {d : ℕ} (hd : d ≠ 0) {m m' : ℕ → ℕ∞}
    (h : ∀ᶠ k in atTop, m' (a * k) ≤ m (a * k) ^ d) : countVol D (n * d) a m' ≤ countVol D n a m := by sorry
