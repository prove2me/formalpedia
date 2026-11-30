-- Prove2me | Theorems.hex_3c.hex_cf.Thm_GlobalTheory_TraceJacobian_det_notMem_span
-- name    : GlobalTheory.TraceJacobian.det_notMem_span
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T05:12:13.362124+00:00
-- url     : https://prove2.me/theorems/3ccfdfee-b142-57df-96c2-c295331104db
-- title:
--   Trace Jacobian: det not Mem span
-- statement:
--   The Trace Jacobian construction uses the det not Mem span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/ConstantDvdTraceOfJacobianFiniteColength.lean#L11-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/ConstantDvdTraceOfJacobianFiniteColength.lean#L11-L35

import Mathlib
import Definitions.hex_cf.hex_01.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_IsUnitDetOfProductMapNeZero
import Definitions.hex_d2.hex_21.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_MvPowerSeriesSubstConstTermsLocalAlgHomSpec
import Definitions.hex_12.hex_83.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsTraceEqFormMulDiagonal
import Definitions.hex_57.hex_54.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ConstantDvdTraceOfJacobianFiniteColength
import Theorems.hex_67.hex_5f.Thm_GlobalTheory_SocleDet_det_notMem_span

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing MvPowerSeries
open scoped TensorProduct
open GlobalTheory GlobalTheory.TraceJacobian

theorem GlobalTheory.TraceJacobian.det_notMem_span (k : Type) [Field k] (σ : Type) [Fintype σ] [DecidableEq σ] (N : ℕ)
    (f : σ → MvPowerSeries σ k) (a : Matrix σ σ (MvPowerSeries σ k))
    (hf : ∀ i, f i = ∑ j, a i j * X j)
    (hN : ∀ i, (X i : MvPowerSeries σ k) ^ N ∈ Ideal.span (Set.range f)) :
    a.det ∉ Ideal.span (Set.range f) := by sorry
