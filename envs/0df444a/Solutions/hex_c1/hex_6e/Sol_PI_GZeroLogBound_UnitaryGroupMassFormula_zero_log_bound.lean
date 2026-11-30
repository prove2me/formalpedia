-- Prove2me | solution 1 for PI.GZeroLogBound.UnitaryGroupMassFormula.zero_log_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:13:56.582064+00:00
-- url     : https://prove2.me/submissions/0c3e6bf7-7e57-4683-bc6c-b41895d4cfce

import Mathlib
import Definitions.hex_ef.hex_c8.Def_Formalism_PeriodIntegrals_GZeroLogBound
import Definitions.hex_4e.hex_b5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GeneralLinearCardBound_ZeroLogBound
import Theorems.hex_73.hex_e2.Thm_PI_GZeroLogBound_UnitaryGroupMassFormula_card_GL_le
import Theorems.hex_1e.hex_12.Thm_Reformulated_AutPerF_Acris_log_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.GZeroLogBound PI.GZeroLogBound.UnitaryGroupMassFormula
open Formalism.BasicNotions
namespace PI.GZeroLogBound.UnitaryGroupMassFormula
theorem _root_.solution (D : D7) : PI.GZeroLogBound.Conclusion0 D := by
  intro Y hY
  unfold lam0
  have hg2 : ∀ k, 2 ≤ D.host.g k := fun k => (D.host.g_prime k).two_le
  have hY2 : (2 : ℝ) ≤ 2 * Y := le_trans (by exact_mod_cast hg2 0) (hY 0)
  have hpos : (0 : ℝ) < 2 * Y := by linarith
  have hk : ∀ k, ((Nat.card (GL (Fin D.R.r) (ZMod (D.host.g k))) : ℕ) : ℝ) ^ D.R.f ≤
      ((2 * Y) ^ (D.R.r * D.R.r)) ^ D.R.f := by
    intro k
    have : NeZero (D.host.g k) := ⟨(D.host.g_prime k).ne_zero⟩
    apply pow_le_pow_left₀ (by positivity)
    calc ((Nat.card (GL (Fin D.R.r) (ZMod (D.host.g k))) : ℕ) : ℝ)
        ≤ ((D.host.g k : ℕ) : ℝ) ^ (D.R.r * D.R.r) := by
          exact_mod_cast card_GL_le D.R.r (D.host.g k)
      _ ≤ (2 * Y) ^ (D.R.r * D.R.r) := pow_le_pow_left₀ (by positivity) (hY k) _
  have hbound : (D.what₂.restRowsFiniteGroupCard : ℝ) ≤ (2 * Y) ^ (2 * D.R.f * D.R.r ^ 2) := by
    rw [D.nd.restN_card_levelGroup_eq]
    push_cast
    rw [Fin.prod_univ_two]
    calc _ ≤ ((2 * Y) ^ (D.R.r * D.R.r)) ^ D.R.f * ((2 * Y) ^ (D.R.r * D.R.r)) ^ D.R.f :=
          mul_le_mul (hk 0) (hk 1) (by positivity) (by positivity)
      _ = _ := by rw [← pow_mul, ← pow_add]; congr 1; ring
  have hc : (0 : ℝ) < D.what₂.restRowsFiniteGroupCard := by exact_mod_cast D.what₂.restRowsFiniteGroupCard_pos
  calc Real.log (D.what₂.restRowsFiniteGroupCard) ≤ Real.log ((2 * Y) ^ (2 * D.R.f * D.R.r ^ 2)) :=
        Real.log_le_log hc hbound
    _ = _ := by rw [Real.log_pow]; push_cast; ring
end PI.GZeroLogBound.UnitaryGroupMassFormula
