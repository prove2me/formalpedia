-- Prove2me | solution 1 for GlobalTheory.QuasiPshTruncation.regMax_slice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T10:49:47.721264+00:00
-- url     : https://prove2.me/submissions/30f321df-12de-4105-9ff7-cb1525cb363f

import Mathlib
import Definitions.hex_8d.hex_a6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IsPotentialPullbackStatement
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_f0.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothAbsOfLeAbs
import Definitions.hex_5b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PshExtensionOffClosedSet

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.QuasiPshTruncation
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open Filter Topology
open scoped ContDiff
noncomputable section
variable {ι : Type*} [Fintype ι]
namespace GlobalTheory.QuasiPshTruncation
theorem _root_.solution {m : ℝ × ℝ → ℝ} (hmC : ContDiff ℝ (⊤ : ℕ∞) m) (hconv : ConvexOn ℝ Set.univ m)
    (hmono : Monotone m) (htr : ∀ a b c, m (a + c, b + c) = m (a, b) + c) (c k : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun t => m (t, c) - k) ∧ (∀ t, 0 ≤ deriv (fun t => m (t, c) - k) t) ∧
      (∀ t, deriv (fun t => m (t, c) - k) t ≤ 1) ∧
      ∀ t, 0 ≤ deriv (deriv (fun t => m (t, c) - k)) t := by
  set G : ℝ → ℝ := fun t => m (t, c) - k with hG
  have hGC : ContDiff ℝ (⊤ : ℕ∞) G :=
    (hmC.comp (contDiff_id.prodMk contDiff_const)).sub contDiff_const
  have hGd : Differentiable ℝ G := hGC.differentiable (by simp)
  have hGm : Monotone G := by
    intro a b hab
    have := hmono (show ((a, c) : ℝ × ℝ) ≤ (b, c) from ⟨hab, le_rfl⟩)
    simp only [hG]; linarith
  have hGl : Monotone (fun t => t - G t) := by
    intro a b hab
    have h1 := hmono (show ((b, c) : ℝ × ℝ) ≤ (a + (b - a), c + (b - a)) from
      ⟨by simp, by simp; linarith⟩)
    have h2 := htr a c (b - a)
    simp only [hG]; linarith
  have hGconv : ConvexOn ℝ Set.univ G := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
    have h := hconv.2 (Set.mem_univ (x, c)) (Set.mem_univ (y, c)) ha hb hab
    have e : a • ((x, c) : ℝ × ℝ) + b • (y, c) = (a • x + b • y, c) := by
      ext
      · simp
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        rw [← add_mul, hab, one_mul]
    rw [e] at h
    simp only [hG, smul_eq_mul] at h ⊢
    have hk : a * k + b * k = k := by rw [← add_mul, hab, one_mul]
    nlinarith
  refine ⟨hGC, fun t => hGm.deriv_nonneg, fun t => ?_, fun t => ?_⟩
  · have h := (hGl.deriv_nonneg (x := t))
    have e : deriv (fun t => t - G t) t = 1 - deriv G t :=
      deriv_sub differentiableAt_id (hGd t) |>.trans (by simp)
    rw [e] at h
    linarith
  · have hmd : Monotone (deriv G) := by
      have := hGconv.monotoneOn_deriv (fun x _ => hGd x)
      exact monotoneOn_univ.1 this
    exact hmd.deriv_nonneg
end GlobalTheory.QuasiPshTruncation
