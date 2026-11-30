-- Prove2me | solution 1 for Formalism.MainNotions.flipTwoThree.diffNorm_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:40:31.335653+00:00
-- url     : https://prove2.me/submissions/c12fc959-fc39-4787-a565-3f10b8ec5c66

import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_6e.hex_44.Def_Formalism_GL3MeanSquares_TraceIntegralityResults
import Definitions.hex_76.hex_06.Def_Formalism_SharpRestriction_GlobalSchurBounds_IntegrableOfContinuousCircleMeasure
import Theorems.hex_ad.hex_fb.Thm_Formalism_MainNotions_flipTwoThree_b_host_v_pos
import Theorems.hex_58.hex_21.Thm_Formalism_MainNotions_flipTwoThree_b_norm_dual
import Theorems.hex_20.hex_31.Thm_Formalism_MainNotions_flipTwoThree_b_prod_emb
import Theorems.hex_7c.hex_2a.Thm_Formalism_MainNotions_flipTwoThree_b_two_v_pow
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_flipTwoThree_b_prod_Tau_sq
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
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
theorem _root_.solution (D : D7) : DiffNorm D := by
  intro β hβ htr
  have h1 := b_norm_dual β hβ htr
  have h2 : (1 : ℝ) ≤ |((Algebra.norm ℚ β : ℚ) : ℝ)| * |(discr D.host.E : ℝ)| := by
    have := (Rat.cast_le (K := ℝ)).2 h1
    push_cast at this
    exact this
  rw [← b_prod_emb, ← b_prod_Tau_sq, ← b_two_v_pow, pow_mul'] at h2
  have hv : 0 < (2 * D.host.v) ^ D.R.f := pow_pos (by have := b_host_v_pos D; linarith) _
  have hP : 0 ≤ ∏ τ : D.what₂.Tau, ‖D.host.emb (plc D τ) β‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _
  rw [← mul_pow] at h2
  have h3 : 1 ≤ (∏ τ : D.what₂.Tau, ‖D.host.emb (plc D τ) β‖) * (2 * D.host.v) ^ D.R.f := by
    by_contra hlt
    rw [not_le] at hlt
    have := pow_lt_one₀ (mul_nonneg hP hv.le) hlt (two_ne_zero)
    linarith
  rw [inv_le_iff_one_le_mul₀ hv]
  exact h3
end Formalism.MainNotions.flipTwoThree
