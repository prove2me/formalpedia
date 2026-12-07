-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HalfInt.poly_le_exp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:03:10.708192+00:00
-- url     : https://prove2.me/submissions/93eab706-aed7-4a33-afe9-f8bd955943fa

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_38.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HalfIntegralEisensteinContinuation
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Ad3 Ad3.S Filter Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HalfInt
namespace GlobalTheory.CompanionTheory.HalfInt
theorem _root_.solution (p : ℕ) (b : ℝ) : ∃ D : ℝ, 0 ≤ D ∧ ∀ s : ℂ, |s.re| ≤ b →
    (1 + ‖s‖) ^ p ≤ D * Real.exp (p * s.im ^ 2) := by
  refine ⟨((1 + |b|) * Real.exp 1) ^ p, by positivity, fun s hs => ?_⟩
  have h1 : 1 + ‖s‖ ≤ (1 + |b|) * Real.exp 1 * Real.exp (s.im ^ 2) := by
    have hn := Complex.norm_le_abs_re_add_abs_im s
    have ht : 1 + |s.im| ≤ Real.exp 1 * Real.exp (s.im ^ 2) := by
      rw [← Real.exp_add]
      have h3 : |s.im| ≤ 1 + s.im ^ 2 := by
        nlinarith [abs_nonneg s.im, sq_abs s.im, sq_nonneg (|s.im| - 1)]
      have h2 := Real.add_one_le_exp (1 + s.im ^ 2)
      nlinarith [sq_nonneg s.im]
    have hb : |s.re| ≤ |b| := hs.trans (le_abs_self b)
    calc 1 + ‖s‖ ≤ 1 + |b| + |s.im| := by linarith
      _ ≤ (1 + |b|) * (1 + |s.im|) := by nlinarith [abs_nonneg b, abs_nonneg s.im]
      _ ≤ (1 + |b|) * (Real.exp 1 * Real.exp (s.im ^ 2)) := by gcongr
      _ = _ := by ring
  calc (1 + ‖s‖) ^ p ≤ ((1 + |b|) * Real.exp 1 * Real.exp (s.im ^ 2)) ^ p := by gcongr
    _ = _ := by rw [mul_pow, ← Real.exp_nat_mul]
end GlobalTheory.CompanionTheory.HalfInt
