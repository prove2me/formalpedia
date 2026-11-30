-- Prove2me | Theorems.hex_47.hex_fa.Thm_GroundTheory_Automorphic_isHilbertSchmidt_of_ae_eq_dual
-- name    : GroundTheory.Automorphic.isHilbertSchmidt_of_ae_eq_dual
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T11:30:13.162812+00:00
-- url     : https://prove2.me/theorems/47fa0432-2885-5ed0-bd9f-ca87d49a654b
-- title:
--   Automorphic: is Hilbert Schmidt of ae eq dual
-- statement:
--   The Automorphic construction uses the is Hilbert Schmidt of ae eq dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/IsHilbertSchmidtOfAeEqDual.lean#L19-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/IsHilbertSchmidtOfAeEqDual.lean#L19-L51

import Mathlib
import Definitions.hex_b6.hex_a5.Def_GroundTheory_AutomorphicForms_QuotientKernel
import Definitions.hex_3e.hex_39.Def_GroundTheory_AutomorphicForms_TraceFormulaConvolution
import Definitions.hex_90.hex_02.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_IsHilbertSchmidtOfAeEqDual
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology Function
open scoped ENNReal Pointwise InnerProductSpace ComplexConjugate
open GroundTheory GroundTheory.Automorphic
noncomputable section
set_option linter.unusedSectionVars false
variable {X : Type*} [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem GroundTheory.Automorphic.isHilbertSchmidt_of_ae_eq_dual (T : H →L[ℂ] Lp ℂ 2 ν) (e : X → StrongDual ℂ H) (B : ℝ)
    (hB : ∀ x, ‖e x‖ ≤ B) (hT : ∀ v, T v =ᵐ[ν] fun x => e x v) : IsHilbertSchmidt T := by sorry
