-- Prove2me | solution 1 for P2M_Formalism_MainNotions_BridgeLemma__rows_HHZ_mono_fabf32d20af6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T09:22:02.350601+00:00
-- url     : https://prove2.me/submissions/8bb2d792-01b8-4b18-b412-b444b9c5a457

import Definitions.hex_f9.hex_ac.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsNDn
import Definitions.hex_d8.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsNDF
import Theorems.hex_0c.hex_e2.Thm_Formalism_MainNotions_BridgeLemma_d_m_eq
import Theorems.hex_26.hex_5d.Thm_Formalism_MainNotions_exp_one_le_b_rpow
import Theorems.hex_90.hex_b0.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_HHZ_cmp_a7ef8b6202f9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.HermitianLatticeCounting Formalism.MainNotions.BridgeLemma
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {large₂ : SizeData₂ D} {X : TermTie D} {u u' : D.what₂.Word} {C1 : ℝ} (Y : LoopTie D large₂ X u u' C1)
namespace Formalism.MainNotions.BridgeLemma₂
theorem _root_.solution (large₂ : SizeData₂ D) (hrd : 0 < D.host.rdE) {c' c : ℝ} (h1 : c' ≤ c) (h2 : 2 ≤ c + c') (Z : GramM D) :
    HHZ D large₂.sc.b c' Z ≤ HHZ D large₂.sc.b c Z := by
  have hb : 1 ≤ large₂.sc.b := by
    have h := exp_one_le_b_rpow large₂ (le_refl (1 : ℝ))
    rw [Real.rpow_one] at h
    linarith [Real.add_one_le_exp (1 : ℝ)]
  refine (rows_HHZ_cmp hrd hb c' c Z).trans ?_
  unfold Cnt.HHZ
  rw [← Real.rpow_mul (by linarith)]
  refine mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hb ?_) (by positivity)
  rw [max_eq_left (by linarith)]
  have hm : (D.R.m : ℝ) = 2 * D.R.rS + 2 := by
    exact_mod_cast Formalism.MainNotions.BridgeLemma.d_m_eq (D := D)
  rw [hm]
  have hf : (0 : ℝ) ≤ D.R.f := Nat.cast_nonneg _
  have hr : (0 : ℝ) ≤ D.R.rS := Nat.cast_nonneg _
  have key : 0 ≤ (2 * (D.R.rS : ℝ) + 2) ^ 2 * D.R.f * (c - c') * (2 * (D.R.rS : ℝ) + 2) * (c + c' - 2) := by
    have a1 : 0 ≤ c - c' := by linarith
    have a2 : 0 ≤ c + c' - 2 := by linarith
    positivity
  have e : c * (2 * (D.R.rS : ℝ) + 2) ^ 2 * D.R.f * (c * (2 * (D.R.rS : ℝ) + 2)) -
      (c' ^ 2 * (2 * (D.R.rS : ℝ) + 2) ^ 3 * D.R.f +
        4 * ((c - c') * (2 * (D.R.rS : ℝ) + 2) ^ 2 * D.R.f * ((D.R.rS : ℝ) + 1))) =
      (2 * (D.R.rS : ℝ) + 2) ^ 2 * D.R.f * (c - c') * (2 * (D.R.rS : ℝ) + 2) * (c + c' - 2) := by ring
  linarith
end Formalism.MainNotions.BridgeLemma₂
