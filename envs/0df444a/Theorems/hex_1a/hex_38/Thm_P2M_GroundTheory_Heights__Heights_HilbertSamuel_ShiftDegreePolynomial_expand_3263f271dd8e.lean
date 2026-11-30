-- Prove2me | Theorems.hex_1a.hex_38.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ShiftDegreePolynomial_expand_3263f271dd8e
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ShiftDegreePolynomial_expand_3263f271dd8e
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:27:29.353671+00:00
-- url     : https://prove2.me/theorems/1a3840a0-0058-5028-b82d-8344091a05cb
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Shift Degree Polynomial expand 3263f271dd8e: P2 M Ground Theory Heights  Heights Hilbert Samuel Shift Degree Polynomial expand 3263f271dd8e
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Shift Degree Polynomial expand 3263f271dd8e construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Shift Degree Polynomial expand 3263f271dd8e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PShiftDegreePolynomial.lean#L31-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PShiftDegreePolynomial.lean#L31-L46

import Mathlib
import Definitions.hex_a2.hex_5b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsShiftDegreePolynomial
import Definitions.hex_95.hex_1a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsHilbert
import Definitions.hex_d3.hex_e3.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_IsMultiHomogIdealIff
import Definitions.hex_a7.hex_63.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PGenericFibreDim
import Definitions.hex_d6.hex_f6.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_IntToRat
import Definitions.hex_36.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PShiftDegreePolynomial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.ShiftDegreePolynomial

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ShiftDegreePolynomial_expand_3263f271dd8e {K : Type} {n : ℕ} (f : (Fin n → K → ℤ) → ℤ)
    (hadd : ∀ (bs : Fin n → K → ℤ) (j : Fin n) (x y : K → ℤ),
      f (Function.update bs j (x + y)) = f (Function.update bs j x) + f (Function.update bs j y))
    (q : ℤ) (a b : K → ℤ) :
    f (fun _ => q • a + b) =
      ∑ s : Finset (Fin n), q ^ s.card * f (s.piecewise (fun _ => a) (fun _ => b)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ShiftDegreePolynomial».«expand» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ShiftDegreePolynomial_expand_3263f271dd8e
