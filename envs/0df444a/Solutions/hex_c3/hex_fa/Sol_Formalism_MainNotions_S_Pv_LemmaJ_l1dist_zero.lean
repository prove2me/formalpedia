-- Prove2me | solution 1 for Formalism.MainNotions.S.Pv.LemmaJ.l1dist_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T13:25:14.179168+00:00
-- url     : https://prove2.me/submissions/6cfb0e4c-b677-47da-a41f-af3f8e7d6402

import Definitions.hex_58.hex_1c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_LemmaJ
import Definitions.hex_84.hex_25.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_AmpUnif

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped ENNReal
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Pv Formalism.MainNotions.S.Pv.LemmaJ
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.Bridge Formalism.MainNotions.S.ThB
namespace Formalism.MainNotions.S.Pv.LemmaJ
theorem _root_.solution {N : ℕ} {x y : Fin N → ℝ} (h : l1dist x y ≤ 0) : x = y := by
  unfold l1dist at h
  have h0 : ∑ i, |x i - y i| = 0 := le_antisymm h (Finset.sum_nonneg fun i _ => abs_nonneg _)
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => abs_nonneg _)] at h0
  funext i
  have := h0 i (Finset.mem_univ i)
  rw [abs_eq_zero, sub_eq_zero] at this
  exact this
end Formalism.MainNotions.S.Pv.LemmaJ
