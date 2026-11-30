-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.appr_shift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T03:33:12.756693+00:00
-- url     : https://prove2.me/submissions/676740c9-a4ff-45bc-b5f0-d6749c8d92ff

import Definitions.hex_10.hex_0c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_IsMultiHomogX
import Definitions.hex_75.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_DimOfMinimal
import Theorems.hex_98.hex_ad.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_coefB_nonneg
import Theorems.hex_5e.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_geoNum_shift_est
import Theorems.hex_c0.hex_9b.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_nrm_natCast


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
theorem _root_.solution (L : ℝ) (m : ℕ) (V : Ideal (MRing ι)) (hS : SymmAt m V) (c : K → ℕ) :
    ∃ K' : ℝ, 0 ≤ K' ∧ ∀ a : K → ℕ, (∀ k, c k ≤ a k) →
      |appr L m V a - appr L m V (a - c)| ≤ K' * m * ((tdeg a : ℝ) + 1) ^ (m - 1) := by
  refine ⟨|L| / m.factorial * coefB m V * tdeg c * (1 + tdeg c) ^ (m - 1), ?_, fun a hca => ?_⟩
  · have := coefB_nonneg m V
    positivity
  have h := geoNum_shift_est m V hS (fun k => (a k : ℤ)) (fun k => (c k : ℤ))
  have e : (fun _ : Fin m => (fun k => (a k : ℤ)) - fun k => (c k : ℤ)) =
      fun _ k => ((a - c) k : ℤ) := by
    funext _ k
    simp [Nat.cast_sub (hca k)]
  rw [e, nrm_natCast, nrm_natCast] at h
  have hd : appr L m V a - appr L m V (a - c) = L / m.factorial *
      ((geoNum m V (fun _ k => (a k : ℤ)) : ℝ) - geoNum m V (fun _ k => ((a - c) k : ℤ))) := by
    simp only [appr]; ring
  have hf : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
  have hB := coefB_nonneg m V
  have hT : (0 : ℝ) ≤ tdeg c := by positivity
  have hN : (0 : ℝ) ≤ tdeg a := by positivity
  rw [hd, abs_mul, abs_div, abs_of_pos hf]
  calc |L| / m.factorial * |(geoNum m V (fun _ k => (a k : ℤ)) : ℝ) -
        geoNum m V (fun _ k => ((a - c) k : ℤ))|
      ≤ |L| / m.factorial * (coefB m V * (m * tdeg c * (tdeg a + 1 + tdeg c) ^ (m - 1))) := by
        gcongr
    _ ≤ |L| / m.factorial * (coefB m V * (m * tdeg c * ((1 + tdeg c) * (tdeg a + 1)) ^ (m - 1))) := by
        gcongr
        nlinarith
    _ = |L| / m.factorial * coefB m V * tdeg c * (1 + tdeg c) ^ (m - 1) * m *
          ((tdeg a : ℝ) + 1) ^ (m - 1) := by
        rw [mul_pow]; ring
end ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
