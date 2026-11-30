-- Prove2me | Theorems.hex_31.hex_96.Thm_GlobalTheory_T_cutoff_interpolation_agrees_far
-- name    : GlobalTheory.T.cutoff_interpolation_agrees_far
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:30:45.361052+00:00
-- url     : https://prove2.me/theorems/3196bd41-f606-49eb-ac28-e309af30f007
-- title:
--   T: cutoff interpolation agrees far
-- statement:
--   The T construction uses the cutoff interpolation agrees far property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CutoffInterpolationAgreesFarStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CutoffInterpolationAgreesFarStatement.lean#L7-L8

import Mathlib
import Definitions.hex_15.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CutoffInterpolationAgreesFar
import Definitions.hex_55.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightBoundConst
import Definitions.hex_bd.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CutoffInterpolationAgreesFarStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology Set GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HermitianInterpolation GlobalTheory.InterpCurv
open scoped ComplexOrder ContDiff
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.cutoff_interpolation_agrees_far : ∀ {ι n : Type} [Fintype ι] [Fintype n] [DecidableEq n] {χ : ℝ → ℝ}, IsCutoff χ → ∀ {κ t R : ℝ}, 2 ≤ R → ∀ {U : Set (ι → ℂ)} {H₀ H : (ι → ℂ) → Matrix n n ℂ} {r : (ι → ℂ) → ℝ}, (∀ z ∈ U, Real.exp 1 ≤ r z) → IsPosFrame U (interp H₀ H fun x => t * cutWeight χ κ R r x) → (∀ z ∈ U, R ^ 3 ≤ r z → interp H₀ H (fun x => t * cutWeight χ κ R r x) z = H₀ z) ∧ ∀ V : Set (ι → ℂ), U ⊆ V → IsPosFrame V H₀ → (∀ z ∈ V \ U, Tendsto r (𝓝[U] z) atTop) → IsPosFrame V fun z => open Classical in if z ∈ U then interp H₀ H (fun x => t * cutWeight χ κ R r x) z else H₀ z := by sorry
