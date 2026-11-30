-- Prove2me | solution 1 for Formalism.MainNotions.flipTwoThree.b_ptB_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T22:14:34.463208+00:00
-- url     : https://prove2.me/submissions/75b86e8a-c5da-431c-b48a-a2417653ecd7

import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_6e.hex_44.Def_Formalism_GL3MeanSquares_TraceIntegralityResults
import Definitions.hex_76.hex_06.Def_Formalism_SharpRestriction_GlobalSchurBounds_IntegrableOfContinuousCircleMeasure
import Theorems.hex_e1.hex_2d.Thm_Formalism_MainNotions_flipTwoThree_b_Tu_pos
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipTwoThree
open Formalism.BasicNotions NumberField Finset
namespace Formalism.MainNotions.flipTwoThree
theorem _root_.solution (D : D7) (u : D.what₂.Word) (Cn : ℝ) (hB : BeOnBd D u Cn) :
    ptB D u ≤ Real.exp (∑ τ, (-((D.fm u).deg τ : ℝ) * Real.log (Tu D u) +
      Cn * D.R.N D.R.m * Real.log (((D.fm u).lam D.R.m τ).spread : ℝ) *
        (∑ i, ((min (leng ((D.fm u).lam D.R.m τ) i) (interlacingGapSum ((D.fm u).lam D.R.m τ) ((D.fm u).sg τ)) : ℤ) : ℝ)) +
      Real.log (dimV ((D.fm u).lam D.R.m τ).w))) := by
  rw [Real.exp_sum]
  unfold ptB
  refine Finset.prod_le_prod (fun τ _ => mul_nonneg (zpow_nonneg (Nat.cast_nonneg _) _) (sq_nonneg _)) fun τ _ => ?_
  rw [add_assoc, Real.exp_add]
  refine mul_le_mul (le_of_eq ?_) (hB τ) (sq_nonneg _) (Real.exp_pos _).le
  rw [← Real.rpow_intCast, Real.rpow_def_of_pos (b_Tu_pos D u)]
  congr 1
  push_cast
  ring
end Formalism.MainNotions.flipTwoThree
