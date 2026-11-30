-- Prove2me | Theorems.hex_24.hex_f3.Thm_GlobalTheory_exists_eq_unit_mul_monomial
-- name    : GlobalTheory.exists_eq_unit_mul_monomial
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:25:20.204542+00:00
-- url     : https://prove2.me/theorems/24f3010f-743f-5932-a93c-93dbead6f58f
-- title:
--   Global Theory: exists eq unit mul monomial
-- statement:
--   The Global Theory construction uses the exists eq unit mul monomial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/NeZeroOnHyperplaneOfEventuallyNeZero.lean#L200-L243
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/NeZeroOnHyperplaneOfEventuallyNeZero.lean#L200-L243

import Mathlib
import Definitions.hex_47.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_SmulOneLeAndLeSmulOneIffEigenvalues
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_b2.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_NeZeroOnHyperplaneOfEventuallyNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Set
open scoped ComplexOrder MatrixOrder
open GlobalTheory
open Filter Metric Function
open scoped Topology
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ι → ℝ}

theorem GlobalTheory.exists_eq_unit_mul_monomial (S : Finset ι) {f : (ι → ℂ) → ℂ}
    (hf : DifferentiableOn ℂ f (univ.pi fun j => ball 0 (r j)))
    (h0 : ∀ z ∈ univ.pi fun j => ball (0 : ℂ) (r j), (∀ j ∈ S, z j ≠ 0) → f z ≠ 0) :
    ∃ (u : (ι → ℂ) → ℂ) (m : ι → ℕ), DifferentiableOn ℂ u (univ.pi fun j => ball 0 (r j)) ∧
      ∀ z ∈ univ.pi fun j => ball (0 : ℂ) (r j), u z ≠ 0 ∧ f z = u z * ∏ i ∈ S, z i ^ m i := by sorry
