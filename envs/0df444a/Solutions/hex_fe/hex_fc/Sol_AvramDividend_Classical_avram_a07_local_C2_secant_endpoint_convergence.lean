-- Prove2me | solution 1 for AvramDividend.Classical.avram_a07_local_C2_secant_endpoint_convergence
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T10:10:13.46103+00:00
-- url     : https://prove2.me/submissions/bbc9c837-3f6e-4d42-bddc-ac81ed1bafca

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
open MeasureTheory Filter Set
open scoped Topology

/-- The secant with derivative on the diagonal is continuous along pairs
whose limiting endpoints lie inside the open C2 interval. -/
theorem solution (v : ℝ → ℝ) (a b : ℝ)
    (hv : ContDiffOn ℝ 2 v (Ioo a b))
    (p r : ℕ → ℝ) (P R : ℝ)
    (hord : ∀ n, r n ≤ p n) (hPR : R ≤ P)
    (hP : P ∈ Ioo a b) (hR : R ∈ Ioo a b)
    (hp : Tendsto p atTop (𝓝 P)) (hr : Tendsto r atTop (𝓝 R)) :
    let Q : ℝ → ℝ → ℝ := fun x y =>
      if x = y then deriv v x else (v x - v y) / (x - y)
    Tendsto (fun n => Q (p n) (r n)) atTop (𝓝 (Q P R)) := by
  classical
  intro Q
  have hder := hv.continuousOn_deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hdiff := hv.differentiableOn (by norm_num)
  by_cases he : P = R
  · subst R
    have hmem : ∀ᶠ n in atTop, p n ∈ Ioo a b ∧ r n ∈ Ioo a b :=
      (hp.eventually (isOpen_Ioo.mem_nhds hP)).and
        (hr.eventually (isOpen_Ioo.mem_nhds hR))
    have hmvt (n : ℕ) (hn : p n ∈ Ioo a b ∧ r n ∈ Ioo a b) :
        ∃ c ∈ Icc (r n) (p n), deriv v c = Q (p n) (r n) := by
      by_cases hh : p n = r n
      · exact ⟨p n, ⟨hord n, le_rfl⟩, by simp [Q, hh]⟩
      · have hsub : Icc (r n) (p n) ⊆ Ioo a b :=
          fun z hz => ⟨hn.2.1.trans_le hz.1, hz.2.trans_lt hn.1.2⟩
        have hc := hv.continuousOn.mono hsub
        have hd : DifferentiableOn ℝ v (Ioo (r n) (p n)) :=
          hdiff.mono (Ioo_subset_Icc_self.trans hsub)
        obtain ⟨c, hc', hce⟩ := exists_deriv_eq_slope v
          (lt_of_le_of_ne (hord n) (Ne.symm hh)) hc hd
        exact ⟨c, ⟨hc'.1.le, hc'.2.le⟩, by simpa [Q, hh] using hce⟩
    let c : ℕ → ℝ := fun n =>
      if hn : p n ∈ Ioo a b ∧ r n ∈ Ioo a b then (hmvt n hn).choose else P
    have hc : ∀ᶠ n in atTop, c n ∈ Icc (r n) (p n) ∧
        deriv v (c n) = Q (p n) (r n) := by
      filter_upwards [hmem] with n hn
      simpa only [c, dif_pos hn] using (hmvt n hn).choose_spec
    have ht : Tendsto c atTop (𝓝 P) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' hr hp
        (hc.mono (fun _ h => h.1.1)) (hc.mono (fun _ h => h.1.2))
    have hd := (hder.continuousAt (isOpen_Ioo.mem_nhds hP)).tendsto.comp ht
    simpa only [Q, if_pos rfl] using
      hd.congr' (hc.mono (fun _ h => h.2))
  · have hlt : R < P := lt_of_le_of_ne hPR (Ne.symm he)
    have hn : ∀ᶠ n in atTop, p n ≠ r n :=
      (hr.eventually_lt hp hlt).mono (fun _ h => ne_of_gt h)
    have hcp := (hv.continuousOn.continuousAt (isOpen_Ioo.mem_nhds hP)).tendsto.comp hp
    have hcr := (hv.continuousOn.continuousAt (isOpen_Ioo.mem_nhds hR)).tendsto.comp hr
    have ht := (hcp.sub hcr).div (hp.sub hr) (sub_ne_zero.mpr he)
    have heq : Q P R = (v P-v R)/(P-R) := by simp [Q, he]
    rw [heq]
    exact ht.congr' (hn.mono (fun _ h => by simp [Q, h]))
