-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.nonnegative_derivative_prevents_downcross
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T10:21:11.660703+00:00
-- url     : https://prove2.me/submissions/54534037-e8d7-4313-aeea-91c1778dd153

import Theorems.hex_bc.hex_ef.Thm_Kyprianou_Ch10_Grey_continuous_path_crosses_strip_on_subinterval
import Mathlib.Analysis.Calculus.Deriv.MeanValue

set_option autoImplicit false
open Set Filter
open scoped Topology

/-- An ODE whose derivative is nonnegative in a strip cannot traverse
the strip downwards, even if the path leaves it at other times. -/
theorem solution (f d : ℝ → ℝ) {T a b : ℝ}
    (hT : 0 ≤ T) (hf : ContinuousOn f (Icc 0 T))
    (hd : ∀ r ∈ Ioo (0 : ℝ) T, HasDerivAt f (d r) r)
    (hpos : ∀ r ∈ Ioo (0 : ℝ) T, f r ∈ Icc a b → 0 ≤ d r)
    (hab : a < b) (hstart : b ≤ f 0) : a < f T := by
  by_contra hlast
  have hnegC : ContinuousOn (fun r => -f r) (Icc 0 T) := hf.neg
  obtain ⟨s,t,hs,hst,htT,hfs,hft,hstrip⟩ :=
    Kyprianou.Ch10.Grey.continuous_path_crosses_strip_on_subinterval (fun r => -f r)
      hT hnegC (neg_le_neg hstart) (neg_lt_neg hab) (neg_le_neg (le_of_not_gt hlast))
  have hm : AntitoneOn (fun r => -f r) (Icc s t) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun r => -d r) (convex_Icc s t)
    · exact hnegC.mono (Icc_subset_Icc hs htT)
    · rw [interior_Icc]
      intro r hr
      have hrt : r ∈ Ioo (0 : ℝ) T := ⟨hs.trans_lt hr.1,hr.2.trans_le htT⟩
      exact (hd r hrt).neg.hasDerivWithinAt
    · rw [interior_Icc]
      intro r hr
      have hrt : r ∈ Ioo (0 : ℝ) T := ⟨hs.trans_lt hr.1,hr.2.trans_le htT⟩
      have hval := hstrip r (Ioo_subset_Icc_self hr)
      have hval' : f r ∈ Icc a b :=
        ⟨neg_le_neg_iff.mp hval.2, neg_le_neg_iff.mp hval.1⟩
      exact neg_nonpos.mpr (hpos r hrt hval')
  have hbad := hm ⟨le_rfl,hst.le⟩ ⟨hst.le,le_rfl⟩ hst.le
  change -f t ≤ -f s at hbad
  rw [hft,hfs] at hbad
  exact (not_le_of_gt (neg_lt_neg hab)) hbad
