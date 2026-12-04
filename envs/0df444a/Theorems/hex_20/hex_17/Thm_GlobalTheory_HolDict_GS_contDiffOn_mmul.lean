-- Prove2me | Theorems.hex_20.hex_17.Thm_GlobalTheory_HolDict_GS_contDiffOn_mmul
-- name    : GlobalTheory.HolDict.GS.contDiffOn_mmul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T16:48:37.64015+00:00
-- url     : https://prove2.me/theorems/201728f9-437a-5197-a682-82e085365da4
-- title:
--   GS: cont Diff On mmul
-- statement:
--   The GS construction uses the cont Diff On mmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmoothGramSchmidtIndefiniteHermitianFrames.lean#L32-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmoothGramSchmidtIndefiniteHermitianFrames.lean#L32-L36

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_94.hex_bd.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_LUStatementPfA
import Definitions.hex_f9.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothGramSchmidtIndefiniteHermitianFrames
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.HolDict ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Up.LUPf
open scoped ContDiff
open GlobalTheory GlobalTheory.HolDict GlobalTheory.HolDict.GS
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E}

theorem GlobalTheory.HolDict.GS.contDiffOn_mmul {m : Type} [Fintype m] (f g : E → Matrix m m ℂ)
    (hf : ∀ i j, ContDiffOn ℝ ∞ (fun x => f x i j) s) (hg : ∀ i j, ContDiffOn ℝ ∞ (fun x => g x i j) s) (i j : m) :
    ContDiffOn ℝ ∞ (fun x => (f x * g x) i j) s := by sorry
