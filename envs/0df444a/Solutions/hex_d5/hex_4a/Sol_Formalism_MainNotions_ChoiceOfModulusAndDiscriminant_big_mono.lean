-- Prove2me | solution 1 for Formalism.MainNotions.ChoiceOfModulusAndDiscriminant.big_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T15:58:18.23263+00:00
-- url     : https://prove2.me/submissions/ecf5d580-a479-4117-a4ad-7ef5359884a9

import Definitions.hex_9f.hex_b9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DiagonalEntryIdentity
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_06.hex_f8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ChoiceOfModulusAndDiscriminant

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory TensorProduct
open scoped ContDiff
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ChoiceOfModulusAndDiscriminant
open Formalism.QuantumDeterminants Formalism.MainNotions.S.TopsChoicePartA
namespace Formalism.MainNotions.ChoiceOfModulusAndDiscriminant
theorem _root_.solution {C C' : ℝ} (h : C ≤ C') {L : Lev} {N : ℕ} {A : ℝ} {mm : ℕ} (hB : Big C' L N A mm) :
    Big C L N A mm := by
  unfold Big at *
  have hp : 0 ≤ ((L.r : ℝ) + 1) ^ 4 *
      ((N : ℝ) * ((2 * L.r + L.k0 + 2 : ℕ) : ℝ) ^ 2 + ((2 * L.r + L.k0 + 2 : ℕ) : ℝ) ^ 3) := by positivity
  have hle : C * ((L.r : ℝ) + 1) ^ 4 *
        ((N : ℝ) * ((2 * L.r + L.k0 + 2 : ℕ) : ℝ) ^ 2 + ((2 * L.r + L.k0 + 2 : ℕ) : ℝ) ^ 3) ≤
      C' * ((L.r : ℝ) + 1) ^ 4 *
        ((N : ℝ) * ((2 * L.r + L.k0 + 2 : ℕ) : ℝ) ^ 2 + ((2 * L.r + L.k0 + 2 : ℕ) : ℝ) ^ 3) := by
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_right h hp
  exact ⟨hle.trans hB.1, hle.trans hB.2⟩
end Formalism.MainNotions.ChoiceOfModulusAndDiscriminant
