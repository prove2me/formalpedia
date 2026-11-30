-- Prove2me | Theorems.hex_1a.hex_e5.Thm_GlobalTheory_QuasiPshTruncation_levi_real_comp
-- name    : GlobalTheory.QuasiPshTruncation.levi_real_comp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:56:30.170154+00:00
-- url     : https://prove2.me/theorems/1ae5ad89-50ad-4ae2-a84f-0d92267eb9c8
-- title:
--   Quasi Psh Truncation: levi real comp
-- statement:
--   The Quasi Psh Truncation construction uses the levi real comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PshExtensionOffClosedSet.lean#L24-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PshExtensionOffClosedSet.lean#L24-L46

import Mathlib
import Definitions.hex_8d.hex_a6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IsPotentialPullbackStatement
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_f0.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothAbsOfLeAbs
import Definitions.hex_5b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PshExtensionOffClosedSet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.QuasiPshTruncation
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open Filter Topology
open scoped ContDiff
noncomputable section
variable {ι : Type*} [Fintype ι]

theorem GlobalTheory.QuasiPshTruncation.levi_real_comp {f : (ι → ℂ) → ℝ} {g : ℝ → ℝ} {z : ι → ℂ} (hf : ContDiffAt ℝ 2 f z)
    (hg : ContDiff ℝ 2 g) (w : ι → ℂ) :
    levi (g ∘ f) z w = deriv g (f z) * levi f z w +
      deriv (deriv g) (f z) * ((fderiv ℝ f z w) ^ 2 + (fderiv ℝ f z (Complex.I • w)) ^ 2) / 4 := by sorry
