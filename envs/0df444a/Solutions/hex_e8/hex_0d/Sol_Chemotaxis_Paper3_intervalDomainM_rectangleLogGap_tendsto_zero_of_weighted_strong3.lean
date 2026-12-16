-- Prove2me | solution 1 for Chemotaxis.Paper3.intervalDomainM_rectangleLogGap_tendsto_zero_of_weighted_strong3
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:17:46.704007+00:00
-- url     : https://prove2.me/submissions/384f1ffc-96d2-4a5c-9f62-29d8d6e41b8e

import Definitions.hex_00.hex_80.Def_Chemotaxis_Paper2_IntervalDomainC2Extraction
import Definitions.hex_2a.hex_b0.Def_Chemotaxis_Paper2_IntervalDomainFluxIntegrandDeriv
import Definitions.hex_5c.hex_31.Def_Chemotaxis_Paper3_IntervalDomainMRectangleLogGap
import Mathlib
import Theorems.hex_6d.hex_1c.Thm_Chemotaxis_Paper3_intervalDomainM_rectangleLogGap_dini_of_argmax_slope_bound
import Theorems.hex_0e.hex_ef.Thm_Chemotaxis_Paper3_intervalDomainM_rectangle_boundary_left_balance
import Theorems.hex_1d.hex_56.Thm_Chemotaxis_Paper3_intervalDomainM_rectangle_boundary_right_balance
import Theorems.hex_8e.hex_1a.Thm_Chemotaxis_Paper3_intervalDomainM_solution_signal_bounds_of_population_box
import Theorems.hex_69.hex_40.Thm_Chemotaxis_Paper3_weightedRectangleVectorField_le_strong3

set_option maxSynthPendingDepth 3

section
noncomputable section
namespace Chemotaxis.MinPersistenceAtoms
/-- **Second-derivative test at a local minimum.**  If `f` is
differentiable near `x`, its derivative has derivative `D` at `x`, and
`x` is a local minimum of `f`, then `0 ≤ D`. -/
theorem deriv2_nonneg_of_isLocalMin {f : ℝ → ℝ} {x D : ℝ}
    (hmin : IsLocalMin f x)
    (hdiff : ∀ᶠ y in nhds x, DifferentiableAt ℝ f y)
    (hf'' : HasDerivAt (deriv f) D x) :
    0 ≤ D := by
  by_contra hD
  push Not at hD
  -- The derivative vanishes at the local minimum.
  have hf'0 : deriv f x = 0 := hmin.deriv_eq_zero
  -- The slope of `deriv f` at `x` tends to `D < 0`; to the right of `x`
  -- this forces `deriv f y < 0`.
  have hslope : Filter.Tendsto (slope (deriv f) x)
      (nhdsWithin x {x}ᶜ) (nhds D) :=
    hasDerivAt_iff_tendsto_slope.mp hf''
  have hev : ∀ᶠ y in nhdsWithin x {x}ᶜ,
      slope (deriv f) x y < D / 2 :=
    hslope.eventually_lt_const (by linarith)
  have hIoi_sub : Set.Ioi x ⊆ ({x}ᶜ : Set ℝ) := fun y hy =>
    Set.mem_compl_singleton_iff.mpr (ne_of_gt hy)
  have hev' : ∀ᶠ y in nhdsWithin x (Set.Ioi x),
      slope (deriv f) x y < D / 2 :=
    hev.filter_mono (nhdsWithin_mono x hIoi_sub)
  have hneg : ∀ᶠ y in nhdsWithin x (Set.Ioi x), deriv f y < 0 := by
    filter_upwards [hev', self_mem_nhdsWithin] with y hy hyI
    have hyx : 0 < y - x := sub_pos.mpr hyI
    have hslope_eq : slope (deriv f) x y = deriv f y / (y - x) := by
      rw [slope_def_field, hf'0]
      ring
    rw [hslope_eq] at hy
    have hD2 : D / 2 < 0 := by linarith
    have := (div_lt_iff₀ hyx).mp (lt_trans hy hD2)
    linarith [this]
  -- Extract concrete radii from the three eventual facts.
  obtain ⟨u, hu_mem, hu_sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hneg
  have hboth : ∀ᶠ y in nhds x, DifferentiableAt ℝ f y ∧ f x ≤ f y :=
    hdiff.and hmin
  rw [Metric.eventually_nhds_iff] at hboth
  obtain ⟨ε, hε, hball⟩ := hboth
  set η : ℝ := min ((u - x) / 2) (ε / 2) with hη_def
  have hux : 0 < u - x := sub_pos.mpr hu_mem
  have hη : 0 < η := lt_min (by linarith) (by linarith)
  -- All points of `[x, x+η]` are differentiable and ≥ f x.
  have hIcc_props : ∀ y ∈ Set.Icc x (x + η),
      DifferentiableAt ℝ f y ∧ f x ≤ f y := by
    intro y hy
    apply hball
    rw [Real.dist_eq, abs_sub_lt_iff]
    constructor
    · have : η ≤ ε / 2 := min_le_right _ _
      linarith [hy.1, hy.2]
    · linarith [hy.1, hy.2, hε]
  -- `deriv f < 0` on the open part.
  have hderiv_neg : ∀ y ∈ Set.Ioo x (x + η), deriv f y < 0 := by
    intro y hy
    apply hu_sub
    have : η ≤ (u - x) / 2 := min_le_left _ _
    exact ⟨hy.1, by linarith [hy.2]⟩
  -- Strict decrease on `[x, x+η]` contradicts the local minimum.
  have hcont : ContinuousOn f (Set.Icc x (x + η)) := fun y hy =>
    ((hIcc_props y hy).1.continuousAt).continuousWithinAt
  have hanti : StrictAntiOn f (Set.Icc x (x + η)) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) hcont
    intro y hy
    rw [interior_Icc] at hy
    exact hderiv_neg y hy
  have hlt : f (x + η) < f x :=
    hanti (Set.left_mem_Icc.mpr (by linarith))
      (Set.right_mem_Icc.mpr (by linarith)) (by linarith)
  have hge : f x ≤ f (x + η) :=
    (hIcc_props (x + η) (Set.right_mem_Icc.mpr (by linarith))).2
  linarith
/-- **Second-derivative test at a local maximum** (negation of the
minimum version). -/
theorem deriv2_nonpos_of_isLocalMax {f : ℝ → ℝ} {x D : ℝ}
    (hmax : IsLocalMax f x)
    (hdiff : ∀ᶠ y in nhds x, DifferentiableAt ℝ f y)
    (hf'' : HasDerivAt (deriv f) D x) :
    D ≤ 0 := by
  have hminneg : IsLocalMin (fun y => -f y) x := hmax.neg
  have hdiffneg : ∀ᶠ y in nhds x, DifferentiableAt ℝ (fun z => -f z) y :=
    hdiff.mono (fun y hy => hy.neg)
  have hf''neg : HasDerivAt (deriv (fun z => -f z)) (-D) x := by
    have heq : deriv (fun z => -f z) = fun y => -deriv f y :=
      funext (fun y => deriv.neg)
    rw [heq]
    exact hf''.neg
  linarith [deriv2_nonneg_of_isLocalMin hminneg hdiffneg hf''neg]
/-- The spatial minimum is attained and bounds slices from below. -/
theorem sliceMin_isMinOn {F : ℝ → ℝ → ℝ} {a b t : ℝ}
    (ht : t ∈ Set.Icc a b)
    (hF : ContinuousOn (Function.uncurry F)
      (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1)) :
    ∃ x ∈ Set.Icc (0:ℝ) 1,
      F t x = sInf (F t '' Set.Icc (0:ℝ) 1) := by
  have hslice : ContinuousOn (F t) (Set.Icc (0:ℝ) 1) := by
    intro x hx
    have := hF (t, x) ⟨ht, hx⟩
    exact (this.comp (Continuous.continuousWithinAt (by fun_prop))
      (fun y hy => ⟨ht, hy⟩) : ContinuousWithinAt (fun y => F t y) _ x)
  have himg : IsCompact (F t '' Set.Icc (0:ℝ) 1) :=
    isCompact_Icc.image_of_continuousOn hslice
  have hne : (F t '' Set.Icc (0:ℝ) 1).Nonempty :=
    ⟨F t 0, Set.mem_image_of_mem _ (Set.left_mem_Icc.mpr zero_le_one)⟩
  obtain ⟨x, hx, hxeq⟩ := himg.sInf_mem hne
  exact ⟨x, hx, hxeq⟩
/-- **Continuity of the minimum trajectory** on a compact slab. -/
theorem sliceMin_continuousOn {F : ℝ → ℝ → ℝ} {a b : ℝ}
    (hF : ContinuousOn (Function.uncurry F)
      (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1)) :
    ContinuousOn (fun t => sInf (F t '' Set.Icc (0:ℝ) 1))
      (Set.Icc a b) := by
  -- Uniform continuity on the compact slab.
  have hcpt : IsCompact (Set.Icc a b ×ˢ Set.Icc (0:ℝ) 1) :=
    isCompact_Icc.prod isCompact_Icc
  have huc := hcpt.uniformContinuousOn_of_continuous hF
  rw [Metric.uniformContinuousOn_iff] at huc
  rw [Metric.continuousOn_iff]
  intro t ht ε hε
  obtain ⟨δ, hδ, hmod⟩ := huc (ε / 2) (by linarith)
  refine ⟨δ, hδ, ?_⟩
  intro s hs hst
  -- One-sided estimate `m s ≤ m t + ε/2` (and symmetrically).
  have hkey : ∀ r r' : ℝ, r ∈ Set.Icc a b → r' ∈ Set.Icc a b →
      dist r r' < δ →
      sInf (F r '' Set.Icc (0:ℝ) 1)
        ≤ sInf (F r' '' Set.Icc (0:ℝ) 1) + ε / 2 := by
    intro r r' hr hr' hrr'
    obtain ⟨x', hx', hx'eq⟩ := sliceMin_isMinOn hr' hF
    have hbdd : BddBelow (F r '' Set.Icc (0:ℝ) 1) := by
      have hslice : ContinuousOn (F r) (Set.Icc (0:ℝ) 1) := by
        intro x hx
        exact ((hF (r, x) ⟨hr, hx⟩).comp
          (Continuous.continuousWithinAt (by fun_prop))
          (fun y hy => ⟨hr, hy⟩) :
            ContinuousWithinAt (fun y => F r y) _ x)
      exact (isCompact_Icc.image_of_continuousOn hslice).bddBelow
    have hmem : F r x' ∈ F r '' Set.Icc (0:ℝ) 1 :=
      Set.mem_image_of_mem _ hx'
    have h1 : sInf (F r '' Set.Icc (0:ℝ) 1) ≤ F r x' := csInf_le hbdd hmem
    have h2 : dist (F r x') (F r' x') < ε / 2 := by
      have := hmod (r, x') ⟨hr, hx'⟩ (r', x') ⟨hr', hx'⟩ ?_
      · simpa [Function.uncurry] using this
      · rw [Prod.dist_eq]
        simp only [dist_self]
        rw [max_eq_left dist_nonneg]
        exact hrr'
    rw [Real.dist_eq] at h2
    have h3 : F r x' ≤ F r' x' + ε / 2 := by
      have := (abs_lt.mp h2).2
      linarith
    rw [← hx'eq]
    linarith
  have hfwd := hkey s t hs ht hst
  have hbwd := hkey t s ht hs (by rwa [dist_comm])
  rw [Real.dist_eq, abs_sub_lt_iff]
  constructor <;> linarith
/-- The spatial maximum is attained and bounds slices from above. -/
theorem sliceMax_isMaxOn {F : ℝ → ℝ → ℝ} {a b t : ℝ}
    (ht : t ∈ Set.Icc a b)
    (hF : ContinuousOn (Function.uncurry F)
      (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1)) :
    ∃ x ∈ Set.Icc (0:ℝ) 1,
      F t x = sSup (F t '' Set.Icc (0:ℝ) 1) := by
  have hslice : ContinuousOn (F t) (Set.Icc (0:ℝ) 1) := by
    intro x hx
    exact ((hF (t, x) ⟨ht, hx⟩).comp
      (Continuous.continuousWithinAt (by fun_prop))
      (fun y hy => ⟨ht, hy⟩) : ContinuousWithinAt (fun y => F t y) _ x)
  have himg : IsCompact (F t '' Set.Icc (0:ℝ) 1) :=
    isCompact_Icc.image_of_continuousOn hslice
  have hne : (F t '' Set.Icc (0:ℝ) 1).Nonempty :=
    ⟨F t 0, Set.mem_image_of_mem _ (Set.left_mem_Icc.mpr zero_le_one)⟩
  obtain ⟨x, hx, hxeq⟩ := himg.sSup_mem hne
  exact ⟨x, hx, hxeq⟩
/-- **Continuity of the maximum trajectory** on a compact slab. -/
theorem sliceMax_continuousOn {F : ℝ → ℝ → ℝ} {a b : ℝ}
    (hF : ContinuousOn (Function.uncurry F)
      (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1)) :
    ContinuousOn (fun t => sSup (F t '' Set.Icc (0:ℝ) 1))
      (Set.Icc a b) := by
  have hcpt : IsCompact (Set.Icc a b ×ˢ Set.Icc (0:ℝ) 1) :=
    isCompact_Icc.prod isCompact_Icc
  have huc := hcpt.uniformContinuousOn_of_continuous hF
  rw [Metric.uniformContinuousOn_iff] at huc
  rw [Metric.continuousOn_iff]
  intro t ht ε hε
  obtain ⟨δ, hδ, hmod⟩ := huc (ε / 2) (by linarith)
  refine ⟨δ, hδ, ?_⟩
  intro s hs hst
  have hkey : ∀ r r' : ℝ, r ∈ Set.Icc a b → r' ∈ Set.Icc a b →
      dist r r' < δ →
      sSup (F r' '' Set.Icc (0:ℝ) 1)
        ≤ sSup (F r '' Set.Icc (0:ℝ) 1) + ε / 2 := by
    intro r r' hr hr' hrr'
    obtain ⟨x', hx', hx'eq⟩ := sliceMax_isMaxOn hr' hF
    have hbdd : BddAbove (F r '' Set.Icc (0:ℝ) 1) := by
      have hslice : ContinuousOn (F r) (Set.Icc (0:ℝ) 1) := by
        intro x hx
        exact ((hF (r, x) ⟨hr, hx⟩).comp
          (Continuous.continuousWithinAt (by fun_prop))
          (fun y hy => ⟨hr, hy⟩) :
            ContinuousWithinAt (fun y => F r y) _ x)
      exact (isCompact_Icc.image_of_continuousOn hslice).bddAbove
    have hmem : F r x' ∈ F r '' Set.Icc (0:ℝ) 1 :=
      Set.mem_image_of_mem _ hx'
    have h1 : F r x' ≤ sSup (F r '' Set.Icc (0:ℝ) 1) := le_csSup hbdd hmem
    have h2 : dist (F r' x') (F r x') < ε / 2 := by
      have := hmod (r', x') ⟨hr', hx'⟩ (r, x') ⟨hr, hx'⟩ ?_
      · simpa [Function.uncurry] using this
      · rw [Prod.dist_eq]
        simp only [dist_self]
        rw [max_eq_left dist_nonneg, dist_comm]
        exact hrr'
    rw [Real.dist_eq] at h2
    have h3 : F r' x' ≤ F r x' + ε / 2 := by
      have := (abs_lt.mp h2).2
      linarith
    rw [← hx'eq]
    linarith
  have hfwd := hkey t s ht hs (by rwa [dist_comm])
  have hbwd := hkey s t hs ht hst
  rw [Real.dist_eq, abs_sub_lt_iff]
  constructor <;> linarith
end Chemotaxis.MinPersistenceAtoms
end
end

section
open Chemotaxis.IntervalDomain Filter Topology
noncomputable section
namespace Chemotaxis.MinPersistenceAtoms
/-- The zero-extension lift attains a local minimum (over `ℝ`) at an interior
spatial argmin. -/
theorem intervalDomainLift_isLocalMin_of_argmin
    {u : intervalDomainPoint → ℝ} {x : intervalDomainPoint}
    (hmin : ∀ y, u x ≤ u y) (hint : x.1 ∈ Set.Ioo (0 : ℝ) 1) :
    IsLocalMin (intervalDomainLift u) x.1 := by
  -- `x.1 ∈ Icc`, so `lift u x.1 = u x`.
  have hxIcc : x.1 ∈ Set.Icc (0:ℝ) 1 := Set.Ioo_subset_Icc_self hint
  have hlift_x : intervalDomainLift u x.1 = u x := by
    rw [intervalDomainLift, dif_pos hxIcc]
  -- On the open interior `(0,1) ∈ 𝓝 x.1`, the lift dominates its value at `x.1`.
  refine Filter.eventually_iff_exists_mem.mpr
    ⟨Set.Ioo (0:ℝ) 1, isOpen_Ioo.mem_nhds hint, fun y hy => ?_⟩
  have hyIcc : y ∈ Set.Icc (0:ℝ) 1 := Set.Ioo_subset_Icc_self hy
  rw [hlift_x, intervalDomainLift, dif_pos hyIcc]
  exact hmin ⟨y, hyIcc⟩
/-- **Vanishing spatial derivative at an interior argmin.** -/
theorem interior_argmin_deriv_zero
    {u : intervalDomainPoint → ℝ} {x : intervalDomainPoint}
    (hmin : ∀ y, u x ≤ u y) (hint : x.1 ∈ Set.Ioo (0 : ℝ) 1)
    (hdiff : DifferentiableAt ℝ (intervalDomainLift u) x.1) :
    HasDerivAt (intervalDomainLift u) 0 x.1 := by
  have hlm := intervalDomainLift_isLocalMin_of_argmin hmin hint
  have hz : deriv (intervalDomainLift u) x.1 = 0 := hlm.deriv_eq_zero
  have := hdiff.hasDerivAt
  rwa [hz] at this
end Chemotaxis.MinPersistenceAtoms
end
end

section
open Chemotaxis.Paper2
open Filter Topology
open Chemotaxis.IntervalDomain
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainMMinPersistence
/-- The faithful general-`m` chemotaxis divergence at a positive spatial
critical point. -/
theorem chemDivM_at_critical
    {p : CM2Params} {u v : intervalDomainPoint → ℝ} {x : intervalDomainPoint}
    {vx vxx : ℝ}
    (hu_pos : 0 < intervalDomainLift u x.1)
    (hux : HasDerivAt (intervalDomainLift u) 0 x.1)
    (hv : HasDerivAt (intervalDomainLift v) vx x.1)
    (hvxx : HasDerivAt (deriv (intervalDomainLift v)) vxx x.1)
    (hvnn : ∀ y, 0 ≤ intervalDomainLift v y) :
    intervalDomainChemotaxisDivM p u v x =
      intervalDomainLift u x.1 ^ p.m *
        (-p.β * (1 + intervalDomainLift v x.1) ^ (-p.β - 1) * vx ^ 2
          + (1 + intervalDomainLift v x.1) ^ (-p.β) * vxx) := by
  set V : ℝ → ℝ := intervalDomainLift v with hV_def
  set U : ℝ → ℝ := intervalDomainLift u with hU_def
  have hpos : ∀ y, (0 : ℝ) < 1 + V y := fun y => by
    have := hvnn y
    rw [hV_def]
    linarith
  have hPeq : (fun y => deriv V y / (1 + V y) ^ p.β) =
      (fun y => deriv V y * (1 + V y) ^ (-p.β)) := by
    funext y
    rw [Real.rpow_neg (le_of_lt (hpos y)), div_eq_mul_inv]
  have hP : HasDerivAt (fun y => deriv V y / (1 + V y) ^ p.β)
      (-p.β * (1 + V x.1) ^ (-p.β - 1) * vx ^ 2
        + (1 + V x.1) ^ (-p.β) * vxx) x.1 := by
    rw [hPeq]
    exact Chemotaxis.MinPersistenceAtoms.flux_integrand_hasDerivAt
      hv hvxx (hpos x.1)
  have hUpow : HasDerivAt (fun y => U y ^ p.m) 0 x.1 := by
    have hchain := hux.rpow_const (p := p.m)
      (Or.inl (ne_of_gt hu_pos))
    convert hchain using 1; ring
  have hFeq :
      (fun y => U y ^ p.m * deriv V y / (1 + V y) ^ p.β) =
        (fun y => U y ^ p.m * (deriv V y / (1 + V y) ^ p.β)) := by
    funext y
    rw [mul_div_assoc]
  have hmul : HasDerivAt
      (fun y => U y ^ p.m * (deriv V y / (1 + V y) ^ p.β))
      (0 * (deriv V x.1 / (1 + V x.1) ^ p.β) +
        U x.1 ^ p.m *
          (-p.β * (1 + V x.1) ^ (-p.β - 1) * vx ^ 2
            + (1 + V x.1) ^ (-p.β) * vxx)) x.1 := by
    have hsimpa := hUpow.mul hP
    exact hsimpa
  rw [intervalDomainChemotaxisDivM, ← hU_def, ← hV_def, hFeq, hmul.deriv]
  ring
end Chemotaxis.Paper2.IntervalDomainMMinPersistence
end
end

section
open Chemotaxis.IntervalDomain Topology
noncomputable section
namespace Chemotaxis.MinPersistenceAtoms
/-- **Nonnegative second derivative at an interior argmin.**  If `x*` is a
spatial argmin of `u` in the open interior and the lift is `C²` there, then
`0 ≤ (lift u)''(x*)`. -/
theorem interior_argmin_deriv2_nonneg
    {u : intervalDomainPoint → ℝ} {x : intervalDomainPoint}
    (hmin : ∀ y, u x ≤ u y) (hint : x.1 ∈ Set.Ioo (0 : ℝ) 1)
    (hu_c2 : ContDiffOn ℝ 2 (intervalDomainLift u) (Set.Ioo (0 : ℝ) 1)) :
    0 ≤ deriv (deriv (intervalDomainLift u)) x.1 := by
  have hlm := intervalDomainLift_isLocalMin_of_argmin hmin hint
  have hdiff_ev : ∀ᶠ y in nhds x.1, DifferentiableAt ℝ (intervalDomainLift u) y := by
    filter_upwards [isOpen_Ioo.mem_nhds hint] with y hy
    exact (hu_c2.differentiableOn (by norm_num)).differentiableAt
      (isOpen_Ioo.mem_nhds hy)
  have hf'' := (contDiffOn_two_hasDerivAt_pair isOpen_Ioo hu_c2 hint).2
  exact deriv2_nonneg_of_isLocalMin hlm hdiff_ev hf''
end Chemotaxis.MinPersistenceAtoms
end
end

section
open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain Chemotaxis.Paper2 Filter Topology
open Chemotaxis.MinPersistenceAtoms (deriv2_nonpos_of_isLocalMax contDiffOn_two_hasDerivAt_pair)
noncomputable section
namespace Chemotaxis.MaxPrincipleAtoms
/-- The zero-extension lift attains a local maximum (over `ℝ`) at an interior
spatial argmax. -/
theorem intervalDomainLift_isLocalMax_of_argmax
    {u : intervalDomainPoint → ℝ} {x : intervalDomainPoint}
    (hmax : ∀ y, u y ≤ u x) (hint : x.1 ∈ Set.Ioo (0 : ℝ) 1) :
    IsLocalMax (intervalDomainLift u) x.1 := by
  have hxIcc : x.1 ∈ Set.Icc (0:ℝ) 1 := Set.Ioo_subset_Icc_self hint
  have hlift_x : intervalDomainLift u x.1 = u x := by
    rw [intervalDomainLift, dif_pos hxIcc]
  refine Filter.eventually_iff_exists_mem.mpr
    ⟨Set.Ioo (0:ℝ) 1, isOpen_Ioo.mem_nhds hint, fun y hy => ?_⟩
  have hyIcc : y ∈ Set.Icc (0:ℝ) 1 := Set.Ioo_subset_Icc_self hy
  rw [hlift_x, intervalDomainLift, dif_pos hyIcc]
  exact hmax ⟨y, hyIcc⟩
/-- **Vanishing spatial derivative at an interior argmax.** -/
theorem interior_argmax_deriv_zero
    {u : intervalDomainPoint → ℝ} {x : intervalDomainPoint}
    (hmax : ∀ y, u y ≤ u x) (hint : x.1 ∈ Set.Ioo (0 : ℝ) 1)
    (hdiff : DifferentiableAt ℝ (intervalDomainLift u) x.1) :
    HasDerivAt (intervalDomainLift u) 0 x.1 := by
  have hlm := intervalDomainLift_isLocalMax_of_argmax hmax hint
  have hz : deriv (intervalDomainLift u) x.1 = 0 := hlm.deriv_eq_zero
  have := hdiff.hasDerivAt
  rwa [hz] at this
/-- **Nonpositive second derivative at an interior argmax.** -/
theorem interior_argmax_deriv2_nonpos
    {u : intervalDomainPoint → ℝ} {x : intervalDomainPoint}
    (hmax : ∀ y, u y ≤ u x) (hint : x.1 ∈ Set.Ioo (0 : ℝ) 1)
    (hu_c2 : ContDiffOn ℝ 2 (intervalDomainLift u) (Set.Ioo (0 : ℝ) 1)) :
    deriv (deriv (intervalDomainLift u)) x.1 ≤ 0 := by
  have hlm := intervalDomainLift_isLocalMax_of_argmax hmax hint
  have hdiff_ev : ∀ᶠ y in nhds x.1, DifferentiableAt ℝ (intervalDomainLift u) y := by
    filter_upwards [isOpen_Ioo.mem_nhds hint] with y hy
    exact (hu_c2.differentiableOn (by norm_num)).differentiableAt
      (isOpen_Ioo.mem_nhds hy)
  have hf'' := (contDiffOn_two_hasDerivAt_pair isOpen_Ioo hu_c2 hint).2
  exact deriv2_nonpos_of_isLocalMax hlm hdiff_ev hf''
end Chemotaxis.MaxPrincipleAtoms
end
end

section
open Filter Topology
namespace Chemotaxis.Paper3
open Chemotaxis.Paper2
noncomputable section
lemma positiveEquilibrium_fst_pos
    (p : CM2Params) (hab : 0 < p.a ∧ 0 < p.b) :
    0 < (positiveEquilibrium p hab).1 := by
  change 0 < (p.a / p.b) ^ (1 / p.α)
  exact Real.rpow_pos_of_pos (div_pos hab.1 hab.2) _
lemma positiveEquilibrium_snd_pos
    (p : CM2Params) (hab : 0 < p.a ∧ 0 < p.b) :
    0 < (positiveEquilibrium p hab).2 := by
  change 0 < p.ν / p.μ * ((p.a / p.b) ^ (1 / p.α)) ^ p.γ
  exact mul_pos (div_pos p.hν p.hμ)
    (Real.rpow_pos_of_pos
      (Real.rpow_pos_of_pos (div_pos hab.1 hab.2) _) _)
lemma positiveEquilibrium_fst_rpow_alpha
    (p : CM2Params) (hab : 0 < p.a ∧ 0 < p.b) :
    (positiveEquilibrium p hab).1 ^ p.α = p.a / p.b := by
  change ((p.a / p.b) ^ (1 / p.α)) ^ p.α = p.a / p.b
  rw [← Real.rpow_mul (div_pos hab.1 hab.2).le]
  have hα_ne : p.α ≠ 0 := ne_of_gt p.hα
  field_simp [hα_ne]
  rw [Real.rpow_one]
lemma positiveEquilibrium_logistic_zero
    (p : CM2Params) (hab : 0 < p.a ∧ 0 < p.b) :
    p.a - p.b * (positiveEquilibrium p hab).1 ^ p.α = 0 := by
  rw [positiveEquilibrium_fst_rpow_alpha p hab]
  field_simp [ne_of_gt hab.2]
  ring
lemma positiveEquilibrium_elliptic_relation
    (p : CM2Params) (hab : 0 < p.a ∧ 0 < p.b) :
    p.μ * (positiveEquilibrium p hab).2 =
      p.ν * (positiveEquilibrium p hab).1 ^ p.γ := by
  change p.μ * (p.ν / p.μ * ((p.a / p.b) ^ (1 / p.α)) ^ p.γ) =
    p.ν * ((p.a / p.b) ^ (1 / p.α)) ^ p.γ
  field_simp [ne_of_gt p.hμ]
lemma PositiveGlobalBoundedSolution.classical
    {D : BoundedDomainData} {p : CM2Params} {u v : ℝ → D.Point → ℝ}
    (h : PositiveGlobalBoundedSolution D p u v) :
    IsPaper2GlobalClassicalSolution D p u v :=
  h.1
end
end Chemotaxis.Paper3
end

section
open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain Chemotaxis.Paper2 Chemotaxis.MaxPrincipleAtoms
open Chemotaxis.MinPersistenceAtoms
open Set Filter Topology
noncomputable section
namespace Chemotaxis.Paper2.Lemma31Closure
/-- **Monotonicity from a one-sided Dini condition on a window `[α,β]`.**  The
general-interval form of `supNorm_nonincreasing_of_dini`, via the same Grönwall
reduction (`le_gronwallBound_of_liminf_deriv_right_le`). -/
theorem mono_of_dini_window {M : ℝ → ℝ} {α β : ℝ}
    (hcont : ContinuousOn M (Set.Icc α β))
    (hDini : ∀ x ∈ Set.Ico α β, ∀ r : ℝ, 0 < r →
      ∃ᶠ z in nhdsWithin x (Set.Ioi x), (z - x)⁻¹ * (M z - M x) < r)
    {t₁ t₂ : ℝ} (h₁ : t₁ ∈ Set.Icc α β) (h₂ : t₂ ∈ Set.Icc α β) (hle : t₁ ≤ t₂) :
    M t₂ ≤ M t₁ := by
  have hsub : Set.Icc t₁ t₂ ⊆ Set.Icc α β := fun s hs =>
    ⟨le_trans h₁.1 hs.1, le_trans hs.2 h₂.2⟩
  have hcont' : ContinuousOn M (Set.Icc t₁ t₂) := hcont.mono hsub
  have hgron := le_gronwallBound_of_liminf_deriv_right_le
    (f := M) (f' := fun _ => 0) (δ := M t₁) (K := 0) (ε := 0) (a := t₁) (b := t₂)
    hcont'
    (by
      intro x hx r hr
      exact hDini x ⟨le_trans h₁.1 hx.1, lt_of_lt_of_le hx.2 h₂.2⟩ r hr)
    (le_refl _) (by intro x _; simp)
  have hbx := hgron t₂ (Set.right_mem_Icc.mpr hle)
  rwa [gronwallBound_ε0, zero_mul, Real.exp_zero, mul_one] at hbx
end Chemotaxis.Paper2.Lemma31Closure
end
end

section
open MeasureTheory intervalIntegral
open Chemotaxis.IntervalDomain Chemotaxis.PDE
open Chemotaxis.PDE.ResolventEstimate
open Chemotaxis.Paper2
open scoped BigOperators
namespace Chemotaxis.Paper3
noncomputable section
theorem unitIntervalResolverGradientOscillationConstant_nonneg
    (p : CM2Params) :
    0 ≤ unitIntervalResolverGradientOscillationConstant p := by
  unfold unitIntervalResolverGradientOscillationConstant
  positivity
end
end Chemotaxis.Paper3
end

section
open Chemotaxis.Paper2
open Filter Set Topology
open Chemotaxis.IntervalDomain Chemotaxis.PDE Chemotaxis.Paper2
open Chemotaxis.MinPersistenceAtoms Chemotaxis.MaxPrincipleAtoms
open Chemotaxis.Paper2.IntervalDomainMMinPersistence
namespace Chemotaxis.Paper3
noncomputable section
/-- Weighted lower flux-coefficient estimate (scalar; re-declared here because
the legacy version is `private`). -/
 theorem rectangleM_fluxCoefficient_lower_of_weight
    {β V Vx Vxx D L q : ℝ}
    (hβ : 0 ≤ β) (hV : 0 ≤ V) (hq : 0 ≤ q) (hD : 0 ≤ D)
    (hφq : (1 + V) ^ (-β) ≤ q)
    (hψq : (1 + V) ^ (-β - 1) ≤ q)
    (hVx : |Vx| ≤ L) (hVxx : -D ≤ Vxx) :
    -(q * (D + β * L ^ 2)) ≤
      -β * (1 + V) ^ (-β - 1) * Vx ^ 2 +
        (1 + V) ^ (-β) * Vxx := by
  have hφ0 : 0 ≤ (1 + V) ^ (-β) :=
    Real.rpow_nonneg (by linarith) _
  have hψ0 : 0 ≤ (1 + V) ^ (-β - 1) :=
    Real.rpow_nonneg (by linarith) _
  have hVx_sq : Vx ^ 2 ≤ L ^ 2 := by
    have habs := abs_le.mp hVx
    nlinarith [sq_nonneg Vx, sq_nonneg L]
  have hψVx : (1 + V) ^ (-β - 1) * Vx ^ 2 ≤ q * L ^ 2 := by
    calc
      (1 + V) ^ (-β - 1) * Vx ^ 2 ≤ q * Vx ^ 2 :=
        mul_le_mul_of_nonneg_right hψq (sq_nonneg _)
      _ ≤ q * L ^ 2 := mul_le_mul_of_nonneg_left hVx_sq hq
  have hgrad : -q * β * L ^ 2 ≤
      -β * (1 + V) ^ (-β - 1) * Vx ^ 2 := by
    have hm := mul_le_mul_of_nonpos_left hψVx (by linarith : -β ≤ 0)
    nlinarith
  have hell : -q * D ≤ (1 + V) ^ (-β) * Vxx := by
    by_cases hxx : 0 ≤ Vxx
    · have hz : -q * D ≤ 0 := by nlinarith [mul_nonneg hq hD]
      exact hz.trans (mul_nonneg hφ0 hxx)
    · have hqxx : q * Vxx ≤ (1 + V) ^ (-β) * Vxx := by
        simpa using mul_le_mul_of_nonpos_right hφq (le_of_not_ge hxx)
      have hDxx : -q * D ≤ q * Vxx := by
        have hm := mul_le_mul_of_nonneg_left hVxx hq
        nlinarith
      exact hDxx.trans hqxx
  linarith
/-- Weighted upper flux-coefficient estimate (scalar). -/
 theorem rectangleM_fluxCoefficient_upper_of_weight
    {β V Vx Vxx D q : ℝ}
    (hβ : 0 ≤ β) (hV : 0 ≤ V) (hq : 0 ≤ q) (hD : 0 ≤ D)
    (hφq : (1 + V) ^ (-β) ≤ q) (hVxx : Vxx ≤ D) :
    -β * (1 + V) ^ (-β - 1) * Vx ^ 2 +
        (1 + V) ^ (-β) * Vxx ≤ q * D := by
  have hφ0 : 0 ≤ (1 + V) ^ (-β) :=
    Real.rpow_nonneg (by linarith) _
  have hψ0 : 0 ≤ (1 + V) ^ (-β - 1) :=
    Real.rpow_nonneg (by linarith) _
  have hgrad : -β * (1 + V) ^ (-β - 1) * Vx ^ 2 ≤ 0 := by
    have : 0 ≤ β * ((1 + V) ^ (-β - 1) * Vx ^ 2) :=
      mul_nonneg hβ (mul_nonneg hψ0 (sq_nonneg _))
    nlinarith
  have hell : (1 + V) ^ (-β) * Vxx ≤ q * D := by
    by_cases hxx : Vxx ≤ 0
    · exact (mul_nonpos_of_nonneg_of_nonpos hφ0 hxx).trans
        (mul_nonneg hq hD)
    · have hφxx : (1 + V) ^ (-β) * Vxx ≤ q * Vxx := by
        simpa using mul_le_mul_of_nonneg_right hφq (le_of_not_ge hxx)
      exact hφxx.trans (mul_le_mul_of_nonneg_left hVxx hq)
  linarith
/-- At an interior spatial maximum of a faithful general-`m` slice, uniform
bounds on both sensitivity weights give the correspondingly weighted upper
rectangle vector field, with chemotaxis prefactor `U^m`. -/
theorem intervalDomainM_rectangle_interior_max_slope_with_weight
    {p : CM2Params} {T t uMin : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ} {x : intervalDomainPoint}
    (q : ℝ) (hq : 0 ≤ q)
    (hweight : (1 + intervalDomainLift (v t) x.1) ^ (-p.β) ≤ q)
    (hweightOne :
      (1 + intervalDomainLift (v t) x.1) ^ (-p.β - 1) ≤ q)
    (hχ : 0 ≤ p.χ₀)
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht : t ∈ Ioo (0 : ℝ) T) (huMin : 0 ≤ uMin)
    (hint : x.1 ∈ Ioo (0 : ℝ) 1)
    (hmax : ∀ y, u t y ≤ u t x)
    (hlo : ∀ y ∈ Icc (0 : ℝ) 1,
      uMin ≤ intervalDomainLift (u t) y) :
    intervalDomain.timeDeriv u t x ≤
      intervalDomainLift (u t) x.1 *
          (p.a - p.b * (intervalDomainLift (u t) x.1) ^ p.α) +
        p.χ₀ * (intervalDomainLift (u t) x.1) ^ p.m *
          (q * (p.ν * ((intervalDomainLift (u t) x.1) ^ p.γ - uMin ^ p.γ) +
            p.β * (unitIntervalResolverGradientOscillationConstant p *
              (p.ν * ((intervalDomainLift (u t) x.1) ^ p.γ -
                uMin ^ p.γ))) ^ 2)) := by
  have ht0 := ht.1
  have htT := ht.2
  obtain ⟨hC2, _, _, _, _, _, _⟩ := hsol.regularity
  have huC2 : ContDiffOn ℝ 2 (intervalDomainLift (u t)) (Ioo (0 : ℝ) 1) :=
    (hC2 t ht).1
  have hvC2 : ContDiffOn ℝ 2 (intervalDomainLift (v t)) (Ioo (0 : ℝ) 1) :=
    (hC2 t ht).2
  have hUeq : intervalDomainLift (u t) x.1 = u t x := by
    rw [intervalDomainLift, dif_pos (Ioo_subset_Icc_self hint)]
  set U : ℝ := intervalDomainLift (u t) x.1 with hU_def
  set D : ℝ := p.ν * (U ^ p.γ - uMin ^ p.γ) with hD_def
  set L : ℝ := unitIntervalResolverGradientOscillationConstant p * D with hL_def
  have hUpos : 0 < U := by
    rw [hUeq]
    exact hsol.u_pos_prime ht0 htT
  have hUmpos : 0 < U ^ p.m := Real.rpow_pos_of_pos hUpos _
  have hhi : ∀ y ∈ Icc (0 : ℝ) 1,
      intervalDomainLift (u t) y ≤ U := by
    intro y hy
    rw [hUeq, intervalDomainLift, dif_pos hy]
    exact hmax ⟨y, hy⟩
  have hD : 0 ≤ D := by
    have hp : uMin ^ p.γ ≤ U ^ p.γ :=
      Real.rpow_le_rpow huMin (hlo x.1 (Ioo_subset_Icc_self hint)) p.hγ.le
    exact mul_nonneg p.hν.le (sub_nonneg.mpr hp)
  have hL : 0 ≤ L := mul_nonneg
    (unitIntervalResolverGradientOscillationConstant_nonneg p) hD
  have hsig := intervalDomainM_solution_signal_bounds_of_population_box
    p hsol ht huMin hlo hhi x.1 (Ioo_subset_Icc_self hint)
  have hvnn : ∀ y, 0 ≤ intervalDomainLift (v t) y := by
    intro y
    unfold intervalDomainLift
    split_ifs
    · exact hsol.v_nonneg ht0 htT
    · exact le_rfl
  have hvpair := contDiffOn_two_hasDerivAt_pair isOpen_Ioo hvC2 hint
  have hvxxEq : deriv (deriv (intervalDomainLift (v t))) x.1 =
      p.μ * intervalDomainLift (v t) x.1 - p.ν * U ^ p.γ := by
    have hpde := hsol.pde_v ht0 htT (x := x) hint
    have hlap : intervalDomainM.laplacian (v t) x =
        deriv (deriv (intervalDomainLift (v t))) x.1 := rfl
    have hVeq : intervalDomainLift (v t) x.1 = v t x := by
      rw [intervalDomainLift, dif_pos (Ioo_subset_Icc_self hint)]
    rw [hlap, ← hUeq, ← hVeq] at hpde
    rw [hU_def]
    linarith
  have hvxxLower : -D ≤ deriv (deriv (intervalDomainLift (v t))) x.1 := by
    have hmul := mul_le_mul_of_nonneg_left hsig.1 p.hμ.le
    have hcancel : p.μ * (p.ν * uMin ^ p.γ / p.μ) =
        p.ν * uMin ^ p.γ := by field_simp [ne_of_gt p.hμ]
    rw [hcancel] at hmul
    rw [hvxxEq]
    rw [hD_def]
    linarith
  have hcoeffLower := rectangleM_fluxCoefficient_lower_of_weight p.hβ
    (hvnn x.1) hq hD
      (by simpa [hU_def] using hweight)
      (by simpa [hU_def] using hweightOne)
      (by simpa [hL_def, hD_def, hU_def] using hsig.2.2) hvxxLower
  have hux0 := interior_argmax_deriv_zero hmax hint
    ((contDiffOn_two_hasDerivAt_pair isOpen_Ioo huC2 hint).1.differentiableAt)
  have hcd := chemDivM_at_critical (p := p) (u := u t) (v := v t) (x := x)
    (by rw [← hU_def]; exact hUpos) hux0 hvpair.1 hvpair.2 hvnn
  have hcdLower : -(U ^ p.m) * (q * (D + p.β * L ^ 2)) ≤
      intervalDomainChemotaxisDivM p (u t) (v t) x := by
    rw [hcd]
    have hm := mul_le_mul_of_nonneg_left hcoeffLower hUmpos.le
    rw [hU_def] at hm
    convert hm using 1 <;> (try rfl)
    ring
  have huxx := interior_argmax_deriv2_nonpos hmax hint huC2
  have hpde : intervalDomain.timeDeriv u t x =
      deriv (deriv (intervalDomainLift (u t))) x.1 -
        p.χ₀ * intervalDomainChemotaxisDivM p (u t) (v t) x +
        U * (p.a - p.b * U ^ p.α) := by
    rw [hUeq]
    exact hsol.pde_u ht0 htT hint
  have hchem := mul_le_mul_of_nonpos_left hcdLower (by linarith : -p.χ₀ ≤ 0)
  change intervalDomain.timeDeriv u t x ≤
    U * (p.a - p.b * U ^ p.α) +
      p.χ₀ * U ^ p.m * (q * (D + p.β * L ^ 2))
  rw [hpde]
  nlinarith
/-- At an interior spatial minimum, a uniform sensitivity-weight bound gives
the correspondingly weighted lower rectangle vector field with prefactor
`U^m`. -/
theorem intervalDomainM_rectangle_interior_min_slope_with_weight
    {p : CM2Params} {T t uMax : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ} {x : intervalDomainPoint}
    (q : ℝ) (hq : 0 ≤ q)
    (hweight : (1 + intervalDomainLift (v t) x.1) ^ (-p.β) ≤ q)
    (hχ : 0 ≤ p.χ₀)
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht : t ∈ Ioo (0 : ℝ) T)
    (hint : x.1 ∈ Ioo (0 : ℝ) 1)
    (hmin : ∀ y, u t x ≤ u t y)
    (hhi : ∀ y ∈ Icc (0 : ℝ) 1,
      intervalDomainLift (u t) y ≤ uMax) :
    -p.χ₀ * q * (intervalDomainLift (u t) x.1) ^ p.m *
          (p.ν * (uMax ^ p.γ -
            (intervalDomainLift (u t) x.1) ^ p.γ)) +
        intervalDomainLift (u t) x.1 *
          (p.a - p.b * (intervalDomainLift (u t) x.1) ^ p.α) ≤
      intervalDomain.timeDeriv u t x := by
  have ht0 := ht.1
  have htT := ht.2
  obtain ⟨hC2, _, _, _, _, _, _⟩ := hsol.regularity
  have huC2 : ContDiffOn ℝ 2 (intervalDomainLift (u t)) (Ioo (0 : ℝ) 1) :=
    (hC2 t ht).1
  have hvC2 : ContDiffOn ℝ 2 (intervalDomainLift (v t)) (Ioo (0 : ℝ) 1) :=
    (hC2 t ht).2
  have hUeq : intervalDomainLift (u t) x.1 = u t x := by
    rw [intervalDomainLift, dif_pos (Ioo_subset_Icc_self hint)]
  set U : ℝ := intervalDomainLift (u t) x.1 with hU_def
  set D : ℝ := p.ν * (uMax ^ p.γ - U ^ p.γ) with hD_def
  have hUpos : 0 < U := by
    rw [hUeq]
    exact hsol.u_pos_prime ht0 htT
  have hUmpos : 0 < U ^ p.m := Real.rpow_pos_of_pos hUpos _
  have hlo : ∀ y ∈ Icc (0 : ℝ) 1, U ≤ intervalDomainLift (u t) y := by
    intro y hy
    rw [hUeq, intervalDomainLift, dif_pos hy]
    exact hmin ⟨y, hy⟩
  have hD : 0 ≤ D := by
    have hp : U ^ p.γ ≤ uMax ^ p.γ :=
      Real.rpow_le_rpow hUpos.le (hhi x.1 (Ioo_subset_Icc_self hint)) p.hγ.le
    exact mul_nonneg p.hν.le (sub_nonneg.mpr hp)
  have hsig := intervalDomainM_solution_signal_bounds_of_population_box
    p hsol ht hUpos.le hlo hhi x.1 (Ioo_subset_Icc_self hint)
  have hvnn : ∀ y, 0 ≤ intervalDomainLift (v t) y := by
    intro y
    unfold intervalDomainLift
    split_ifs
    · exact hsol.v_nonneg ht0 htT
    · exact le_rfl
  have hvpair := contDiffOn_two_hasDerivAt_pair isOpen_Ioo hvC2 hint
  have hvxxEq : deriv (deriv (intervalDomainLift (v t))) x.1 =
      p.μ * intervalDomainLift (v t) x.1 - p.ν * U ^ p.γ := by
    have hpde := hsol.pde_v ht0 htT (x := x) hint
    have hlap : intervalDomainM.laplacian (v t) x =
        deriv (deriv (intervalDomainLift (v t))) x.1 := rfl
    have hVeq : intervalDomainLift (v t) x.1 = v t x := by
      rw [intervalDomainLift, dif_pos (Ioo_subset_Icc_self hint)]
    rw [hlap, ← hUeq, ← hVeq] at hpde
    rw [hU_def]
    linarith
  have hvxxUpper : deriv (deriv (intervalDomainLift (v t))) x.1 ≤ D := by
    have hmul := mul_le_mul_of_nonneg_left hsig.2.1 p.hμ.le
    have hcancel : p.μ * (p.ν * uMax ^ p.γ / p.μ) =
        p.ν * uMax ^ p.γ := by field_simp [ne_of_gt p.hμ]
    rw [hcancel] at hmul
    rw [hvxxEq]
    rw [hD_def]
    linarith
  have hcoeffUpper := rectangleM_fluxCoefficient_upper_of_weight
    (Vx := deriv (intervalDomainLift (v t)) x.1)
    p.hβ (hvnn x.1) hq hD (by simpa [hU_def] using hweight) hvxxUpper
  have hux0 := interior_argmin_deriv_zero hmin hint
    ((contDiffOn_two_hasDerivAt_pair isOpen_Ioo huC2 hint).1.differentiableAt)
  have hcd := chemDivM_at_critical (p := p) (u := u t) (v := v t) (x := x)
    (by rw [← hU_def]; exact hUpos) hux0 hvpair.1 hvpair.2 hvnn
  have hcdUpper : intervalDomainChemotaxisDivM p (u t) (v t) x ≤
      U ^ p.m * (q * D) := by
    rw [hcd]
    have hm := mul_le_mul_of_nonneg_left hcoeffUpper hUmpos.le
    simpa [hU_def] using hm
  have huxx := interior_argmin_deriv2_nonneg hmin hint huC2
  have hpde : intervalDomain.timeDeriv u t x =
      deriv (deriv (intervalDomainLift (u t))) x.1 -
        p.χ₀ * intervalDomainChemotaxisDivM p (u t) (v t) x +
        U * (p.a - p.b * U ^ p.α) := by
    rw [hUeq]
    exact hsol.pde_u ht0 htT hint
  have hchem := mul_le_mul_of_nonpos_left hcdUpper (by linarith : -p.χ₀ ≤ 0)
  change -p.χ₀ * q * U ^ p.m * D + U * (p.a - p.b * U ^ p.α) ≤
    intervalDomain.timeDeriv u t x
  rw [hpde]
  nlinarith
end
end Chemotaxis.Paper3
end

section
open Chemotaxis.Paper2
open Set Filter Topology
open Chemotaxis.IntervalDomain Chemotaxis.PDE Chemotaxis.Paper2
open Chemotaxis.MinPersistenceAtoms Chemotaxis.MaxPrincipleAtoms
open Chemotaxis.Paper2.IntervalDomainMMinPersistence
namespace Chemotaxis.Paper3
noncomputable section
 theorem boundaryM_weighted_factor_lower_of_weight
    {β V z D q : ℝ} (hV : 0 ≤ V) (hq : 0 ≤ q)
    (hD : 0 ≤ D) (hφq : (1 + V) ^ (-β) ≤ q) (hz : -D ≤ z) :
    -q * D ≤ (1 + V) ^ (-β) * z := by
  have hφ0 : 0 ≤ (1 + V) ^ (-β) := Real.rpow_nonneg (by linarith) _
  by_cases hz0 : 0 ≤ z
  · exact (by nlinarith [mul_nonneg hq hD] : -q * D ≤ 0).trans
      (mul_nonneg hφ0 hz0)
  · have hqz : q * z ≤ (1 + V) ^ (-β) * z := by
      simpa using mul_le_mul_of_nonpos_right hφq (le_of_not_ge hz0)
    have hDz : -q * D ≤ q * z := by
      have hm := mul_le_mul_of_nonneg_left hz hq
      nlinarith
    exact hDz.trans hqz
 theorem boundaryM_weighted_factor_upper_of_weight
    {β V z D q : ℝ} (hV : 0 ≤ V) (hq : 0 ≤ q)
    (hD : 0 ≤ D) (hφq : (1 + V) ^ (-β) ≤ q) (hz : z ≤ D) :
    (1 + V) ^ (-β) * z ≤ q * D := by
  have hφ0 : 0 ≤ (1 + V) ^ (-β) := Real.rpow_nonneg (by linarith) _
  by_cases hz0 : z ≤ 0
  · exact (mul_nonpos_of_nonneg_of_nonpos hφ0 hz0).trans
      (mul_nonneg hq hD)
  · have hφz : (1 + V) ^ (-β) * z ≤ q * z := by
      simpa using mul_le_mul_of_nonneg_right hφq (le_of_not_ge hz0)
    exact hφz.trans (mul_le_mul_of_nonneg_left hz hq)
/-- Left-boundary maximum slope under a uniform sensitivity-weight bound. -/
theorem intervalDomainM_rectangle_boundary_left_max_slope_with_weight
    {p : CM2Params} {T t uMin : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (q : ℝ) (hq : 0 ≤ q)
    (hweight : (1 + intervalDomainLift (v t) 0) ^ (-p.β) ≤ q)
    (hχ : 0 ≤ p.χ₀)
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht : t ∈ Ioo (0 : ℝ) T) (huMin : 0 ≤ uMin)
    (hlo : ∀ y ∈ Icc (0 : ℝ) 1,
      uMin ≤ intervalDomainLift (u t) y)
    (hhi : ∀ y ∈ Icc (0 : ℝ) 1,
      intervalDomainLift (u t) y ≤ intervalDomainLift (u t) 0) :
    deriv (fun r => intervalDomainLift (u r) 0) t ≤
      intervalDomainLift (u t) 0 *
          (p.a - p.b * (intervalDomainLift (u t) 0) ^ p.α) +
        p.χ₀ * (intervalDomainLift (u t) 0) ^ p.m *
          (q * (p.ν * ((intervalDomainLift (u t) 0) ^ p.γ - uMin ^ p.γ) +
            p.β * (unitIntervalResolverGradientOscillationConstant p *
              (p.ν * ((intervalDomainLift (u t) 0) ^ p.γ -
                uMin ^ p.γ))) ^ 2)) := by
  let U := intervalDomainLift (u t) 0
  let V := intervalDomainLift (v t) 0
  let D := p.ν * (U ^ p.γ - uMin ^ p.γ)
  let L := unitIntervalResolverGradientOscillationConstant p * D
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hUpos : 0 < U := by
    dsimp [U]; rw [intervalDomainLift, dif_pos h0]
    exact hsol.u_pos_prime ht.1 ht.2
  have hUmpos : 0 < U ^ p.m := Real.rpow_pos_of_pos hUpos _
  have hD : 0 ≤ D := by
    have hp := Real.rpow_le_rpow huMin (hlo 0 h0) p.hγ.le
    exact mul_nonneg p.hν.le (sub_nonneg.mpr hp)
  have hL : 0 ≤ L := mul_nonneg
    (unitIntervalResolverGradientOscillationConstant_nonneg p) hD
  have hsig := intervalDomainM_solution_signal_bounds_of_population_box
    p hsol ht huMin hlo hhi 0 h0
  have hVnn : 0 ≤ V := by
    dsimp [V]; rw [intervalDomainLift, dif_pos h0]
    exact hsol.v_nonneg ht.1 ht.2
  have hfactor : -D ≤ p.μ * V - p.ν * U ^ p.γ := by
    have hm := mul_le_mul_of_nonneg_left hsig.1 p.hμ.le
    have hc : p.μ * (p.ν * uMin ^ p.γ / p.μ) =
        p.ν * uMin ^ p.γ := by field_simp [ne_of_gt p.hμ]
    rw [hc] at hm
    dsimp [D, U, V]; linarith
  have hweighted := boundaryM_weighted_factor_lower_of_weight
    hVnn hq hD (by simpa [V] using hweight) hfactor
  have hCL : -(U ^ p.m) * (q * D) ≤
      (U ^ p.m) * ((1 + V) ^ (-p.β) * (p.μ * V - p.ν * U ^ p.γ)) := by
    have hm := mul_le_mul_of_nonneg_left hweighted hUmpos.le
    nlinarith
  have hbal := (intervalDomainM_rectangle_boundary_left_balance hsol ht).1
    (fun y hy => hhi y (Ioo_subset_Icc_self hy))
  have hchem := mul_le_mul_of_nonpos_left hCL (by linarith : -p.χ₀ ≤ 0)
  have hextra : 0 ≤ p.χ₀ * U ^ p.m * (q * (p.β * L ^ 2)) :=
    mul_nonneg (mul_nonneg hχ hUmpos.le)
      (mul_nonneg hq (mul_nonneg p.hβ (sq_nonneg L)))
  change deriv (fun r => intervalDomainLift (u r) 0) t ≤
    U * (p.a - p.b * U ^ p.α) +
      p.χ₀ * U ^ p.m * (q * (D + p.β * L ^ 2))
  change deriv (fun r => intervalDomainLift (u r) 0) t ≤
    U * (p.a - p.b * U ^ p.α) -
      p.χ₀ * U ^ p.m * ((1 + V) ^ (-p.β) *
        (p.μ * V - p.ν * U ^ p.γ)) at hbal
  nlinarith
/-- Left-boundary minimum slope under a uniform sensitivity-weight bound. -/
theorem intervalDomainM_rectangle_boundary_left_min_slope_with_weight
    {p : CM2Params} {T t uMax : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (q : ℝ) (hq : 0 ≤ q)
    (hweight : (1 + intervalDomainLift (v t) 0) ^ (-p.β) ≤ q)
    (hχ : 0 ≤ p.χ₀)
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht : t ∈ Ioo (0 : ℝ) T)
    (hlo : ∀ y ∈ Icc (0 : ℝ) 1,
      intervalDomainLift (u t) 0 ≤ intervalDomainLift (u t) y)
    (hhi : ∀ y ∈ Icc (0 : ℝ) 1,
      intervalDomainLift (u t) y ≤ uMax) :
    -p.χ₀ * q * (intervalDomainLift (u t) 0) ^ p.m *
          (p.ν * (uMax ^ p.γ -
            (intervalDomainLift (u t) 0) ^ p.γ)) +
        intervalDomainLift (u t) 0 *
          (p.a - p.b * (intervalDomainLift (u t) 0) ^ p.α) ≤
      deriv (fun r => intervalDomainLift (u r) 0) t := by
  let U := intervalDomainLift (u t) 0
  let V := intervalDomainLift (v t) 0
  let D := p.ν * (uMax ^ p.γ - U ^ p.γ)
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hUpos : 0 < U := by
    dsimp [U]; rw [intervalDomainLift, dif_pos h0]
    exact hsol.u_pos_prime ht.1 ht.2
  have hUmpos : 0 < U ^ p.m := Real.rpow_pos_of_pos hUpos _
  have hD : 0 ≤ D := by
    have hp := Real.rpow_le_rpow hUpos.le (hhi 0 h0) p.hγ.le
    exact mul_nonneg p.hν.le (sub_nonneg.mpr hp)
  have hsig := intervalDomainM_solution_signal_bounds_of_population_box
    p hsol ht hUpos.le hlo hhi 0 h0
  have hVnn : 0 ≤ V := by
    dsimp [V]; rw [intervalDomainLift, dif_pos h0]
    exact hsol.v_nonneg ht.1 ht.2
  have hfactor : p.μ * V - p.ν * U ^ p.γ ≤ D := by
    have hm := mul_le_mul_of_nonneg_left hsig.2.1 p.hμ.le
    have hc : p.μ * (p.ν * uMax ^ p.γ / p.μ) =
        p.ν * uMax ^ p.γ := by field_simp [ne_of_gt p.hμ]
    rw [hc] at hm
    dsimp [D, U, V]; linarith
  have hweighted := boundaryM_weighted_factor_upper_of_weight
    hVnn hq hD (by simpa [V] using hweight) hfactor
  have hCL :
      (U ^ p.m) * ((1 + V) ^ (-p.β) * (p.μ * V - p.ν * U ^ p.γ)) ≤
        (U ^ p.m) * (q * D) := mul_le_mul_of_nonneg_left hweighted hUmpos.le
  have hbal := (intervalDomainM_rectangle_boundary_left_balance hsol ht).2
    (fun y hy => hlo y (Ioo_subset_Icc_self hy))
  have hchem := mul_le_mul_of_nonpos_left hCL (by linarith : -p.χ₀ ≤ 0)
  change -p.χ₀ * q * U ^ p.m * D + U * (p.a - p.b * U ^ p.α) ≤
    deriv (fun r => intervalDomainLift (u r) 0) t
  change U * (p.a - p.b * U ^ p.α) -
      p.χ₀ * U ^ p.m * ((1 + V) ^ (-p.β) *
        (p.μ * V - p.ν * U ^ p.γ)) ≤
    deriv (fun r => intervalDomainLift (u r) 0) t at hbal
  nlinarith
/-- Right-boundary maximum slope under a uniform sensitivity-weight bound. -/
theorem intervalDomainM_rectangle_boundary_right_max_slope_with_weight
    {p : CM2Params} {T t uMin : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (q : ℝ) (hq : 0 ≤ q)
    (hweight : (1 + intervalDomainLift (v t) 1) ^ (-p.β) ≤ q)
    (hχ : 0 ≤ p.χ₀)
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht : t ∈ Ioo (0 : ℝ) T) (huMin : 0 ≤ uMin)
    (hlo : ∀ y ∈ Icc (0 : ℝ) 1,
      uMin ≤ intervalDomainLift (u t) y)
    (hhi : ∀ y ∈ Icc (0 : ℝ) 1,
      intervalDomainLift (u t) y ≤ intervalDomainLift (u t) 1) :
    deriv (fun r => intervalDomainLift (u r) 1) t ≤
      intervalDomainLift (u t) 1 *
          (p.a - p.b * (intervalDomainLift (u t) 1) ^ p.α) +
        p.χ₀ * (intervalDomainLift (u t) 1) ^ p.m *
          (q * (p.ν * ((intervalDomainLift (u t) 1) ^ p.γ - uMin ^ p.γ) +
            p.β * (unitIntervalResolverGradientOscillationConstant p *
              (p.ν * ((intervalDomainLift (u t) 1) ^ p.γ -
                uMin ^ p.γ))) ^ 2)) := by
  let U := intervalDomainLift (u t) 1
  let V := intervalDomainLift (v t) 1
  let D := p.ν * (U ^ p.γ - uMin ^ p.γ)
  let L := unitIntervalResolverGradientOscillationConstant p * D
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hUpos : 0 < U := by
    dsimp [U]; rw [intervalDomainLift, dif_pos h1]
    exact hsol.u_pos_prime ht.1 ht.2
  have hUmpos : 0 < U ^ p.m := Real.rpow_pos_of_pos hUpos _
  have hD : 0 ≤ D := by
    have hp := Real.rpow_le_rpow huMin (hlo 1 h1) p.hγ.le
    exact mul_nonneg p.hν.le (sub_nonneg.mpr hp)
  have hL : 0 ≤ L := mul_nonneg
    (unitIntervalResolverGradientOscillationConstant_nonneg p) hD
  have hsig := intervalDomainM_solution_signal_bounds_of_population_box
    p hsol ht huMin hlo hhi 1 h1
  have hVnn : 0 ≤ V := by
    dsimp [V]; rw [intervalDomainLift, dif_pos h1]
    exact hsol.v_nonneg ht.1 ht.2
  have hfactor : -D ≤ p.μ * V - p.ν * U ^ p.γ := by
    have hm := mul_le_mul_of_nonneg_left hsig.1 p.hμ.le
    have hc : p.μ * (p.ν * uMin ^ p.γ / p.μ) =
        p.ν * uMin ^ p.γ := by field_simp [ne_of_gt p.hμ]
    rw [hc] at hm
    dsimp [D, U, V]; linarith
  have hweighted := boundaryM_weighted_factor_lower_of_weight
    hVnn hq hD (by simpa [V] using hweight) hfactor
  have hCL : -(U ^ p.m) * (q * D) ≤
      (U ^ p.m) * ((1 + V) ^ (-p.β) * (p.μ * V - p.ν * U ^ p.γ)) := by
    have hm := mul_le_mul_of_nonneg_left hweighted hUmpos.le
    nlinarith
  have hbal := (intervalDomainM_rectangle_boundary_right_balance hsol ht).1
    (fun y hy => hhi y (Ioo_subset_Icc_self hy))
  have hchem := mul_le_mul_of_nonpos_left hCL (by linarith : -p.χ₀ ≤ 0)
  have hextra : 0 ≤ p.χ₀ * U ^ p.m * (q * (p.β * L ^ 2)) :=
    mul_nonneg (mul_nonneg hχ hUmpos.le)
      (mul_nonneg hq (mul_nonneg p.hβ (sq_nonneg L)))
  change deriv (fun r => intervalDomainLift (u r) 1) t ≤
    U * (p.a - p.b * U ^ p.α) +
      p.χ₀ * U ^ p.m * (q * (D + p.β * L ^ 2))
  change deriv (fun r => intervalDomainLift (u r) 1) t ≤
    U * (p.a - p.b * U ^ p.α) -
      p.χ₀ * U ^ p.m * ((1 + V) ^ (-p.β) *
        (p.μ * V - p.ν * U ^ p.γ)) at hbal
  nlinarith
/-- Right-boundary minimum slope under a uniform sensitivity-weight bound. -/
theorem intervalDomainM_rectangle_boundary_right_min_slope_with_weight
    {p : CM2Params} {T t uMax : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (q : ℝ) (hq : 0 ≤ q)
    (hweight : (1 + intervalDomainLift (v t) 1) ^ (-p.β) ≤ q)
    (hχ : 0 ≤ p.χ₀)
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht : t ∈ Ioo (0 : ℝ) T)
    (hlo : ∀ y ∈ Icc (0 : ℝ) 1,
      intervalDomainLift (u t) 1 ≤ intervalDomainLift (u t) y)
    (hhi : ∀ y ∈ Icc (0 : ℝ) 1,
      intervalDomainLift (u t) y ≤ uMax) :
    -p.χ₀ * q * (intervalDomainLift (u t) 1) ^ p.m *
          (p.ν * (uMax ^ p.γ -
            (intervalDomainLift (u t) 1) ^ p.γ)) +
        intervalDomainLift (u t) 1 *
          (p.a - p.b * (intervalDomainLift (u t) 1) ^ p.α) ≤
      deriv (fun r => intervalDomainLift (u r) 1) t := by
  let U := intervalDomainLift (u t) 1
  let V := intervalDomainLift (v t) 1
  let D := p.ν * (uMax ^ p.γ - U ^ p.γ)
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hUpos : 0 < U := by
    dsimp [U]; rw [intervalDomainLift, dif_pos h1]
    exact hsol.u_pos_prime ht.1 ht.2
  have hUmpos : 0 < U ^ p.m := Real.rpow_pos_of_pos hUpos _
  have hD : 0 ≤ D := by
    have hp := Real.rpow_le_rpow hUpos.le (hhi 1 h1) p.hγ.le
    exact mul_nonneg p.hν.le (sub_nonneg.mpr hp)
  have hsig := intervalDomainM_solution_signal_bounds_of_population_box
    p hsol ht hUpos.le hlo hhi 1 h1
  have hVnn : 0 ≤ V := by
    dsimp [V]; rw [intervalDomainLift, dif_pos h1]
    exact hsol.v_nonneg ht.1 ht.2
  have hfactor : p.μ * V - p.ν * U ^ p.γ ≤ D := by
    have hm := mul_le_mul_of_nonneg_left hsig.2.1 p.hμ.le
    have hc : p.μ * (p.ν * uMax ^ p.γ / p.μ) =
        p.ν * uMax ^ p.γ := by field_simp [ne_of_gt p.hμ]
    rw [hc] at hm
    dsimp [D, U, V]; linarith
  have hweighted := boundaryM_weighted_factor_upper_of_weight
    hVnn hq hD (by simpa [V] using hweight) hfactor
  have hCL :
      (U ^ p.m) * ((1 + V) ^ (-p.β) * (p.μ * V - p.ν * U ^ p.γ)) ≤
        (U ^ p.m) * (q * D) := mul_le_mul_of_nonneg_left hweighted hUmpos.le
  have hbal := (intervalDomainM_rectangle_boundary_right_balance hsol ht).2
    (fun y hy => hlo y (Ioo_subset_Icc_self hy))
  have hchem := mul_le_mul_of_nonpos_left hCL (by linarith : -p.χ₀ ≤ 0)
  change -p.χ₀ * q * U ^ p.m * D + U * (p.a - p.b * U ^ p.α) ≤
    deriv (fun r => intervalDomainLift (u r) 1) t
  change U * (p.a - p.b * U ^ p.α) -
      p.χ₀ * U ^ p.m * ((1 + V) ^ (-p.β) *
        (p.μ * V - p.ν * U ^ p.γ)) ≤
    deriv (fun r => intervalDomainLift (u r) 1) t at hbal
  nlinarith
end
end Chemotaxis.Paper3
end

section
open Chemotaxis.Paper2
open Set
open Chemotaxis.IntervalDomain Chemotaxis.Paper2
namespace Chemotaxis.Paper3
noncomputable section
/-- Weighted rectangle upper slope at any attained closed-interval spatial
maximum, faithful `u^m` flux. -/
theorem intervalDomainM_rectangle_max_slope_of_argmax_with_weight
    {p : CM2Params} {T t uMin : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ} {x : intervalDomainPoint}
    (q : ℝ) (hq : 0 ≤ q)
    (hweight : ∀ y ∈ Icc (0 : ℝ) 1,
      (1 + intervalDomainLift (v t) y) ^ (-p.β) ≤ q)
    (hweightOne : ∀ y ∈ Icc (0 : ℝ) 1,
      (1 + intervalDomainLift (v t) y) ^ (-p.β - 1) ≤ q)
    (hχ : 0 ≤ p.χ₀)
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht : t ∈ Ioo (0 : ℝ) T) (huMin : 0 ≤ uMin)
    (hmax : ∀ y, u t y ≤ u t x)
    (hlo : ∀ y ∈ Icc (0 : ℝ) 1,
      uMin ≤ intervalDomainLift (u t) y) :
    intervalDomain.timeDeriv u t x ≤
      intervalDomainLift (u t) x.1 *
          (p.a - p.b * (intervalDomainLift (u t) x.1) ^ p.α) +
        p.χ₀ * (intervalDomainLift (u t) x.1) ^ p.m *
          (q * (p.ν * ((intervalDomainLift (u t) x.1) ^ p.γ - uMin ^ p.γ) +
            p.β * (unitIntervalResolverGradientOscillationConstant p *
              (p.ν * ((intervalDomainLift (u t) x.1) ^ p.γ -
                uMin ^ p.γ))) ^ 2)) := by
  rcases lt_or_eq_of_le x.2.1 with hx0 | hx0
  · rcases lt_or_eq_of_le x.2.2 with hx1 | hx1
    · exact intervalDomainM_rectangle_interior_max_slope_with_weight
        q hq (hweight x.1 x.2) (hweightOne x.1 x.2)
          hχ hsol ht huMin ⟨hx0, hx1⟩ hmax hlo
    · have hx11 : x.1 = 1 := hx1
      have hlift1 : intervalDomainLift (u t) 1 = u t x := by
        rw [intervalDomainLift,
          dif_pos (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 from ⟨zero_le_one, le_rfl⟩)]
        exact congrArg (u t) (Subtype.ext hx11.symm)
      have hhi : ∀ y ∈ Icc (0 : ℝ) 1,
          intervalDomainLift (u t) y ≤ intervalDomainLift (u t) 1 := by
        intro y hy
        rw [hlift1, intervalDomainLift, dif_pos hy]
        exact hmax ⟨y, hy⟩
      have hb := intervalDomainM_rectangle_boundary_right_max_slope_with_weight
        q hq (hweight 1 ⟨zero_le_one, le_rfl⟩) hχ hsol ht huMin hlo hhi
      have htd : intervalDomain.timeDeriv u t x =
          deriv (fun r => intervalDomainLift (u r) 1) t := by
        change deriv (fun s => u s x) t =
          deriv (fun r => intervalDomainLift (u r) 1) t
        congr 1
        funext r
        rw [intervalDomainLift,
          dif_pos (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 from ⟨zero_le_one, le_rfl⟩)]
        exact (congrArg (u r) (Subtype.ext hx11.symm)).symm
      rw [hx11, htd]
      exact hb
  · have hx10 : x.1 = 0 := hx0.symm
    have hlift0 : intervalDomainLift (u t) 0 = u t x := by
      rw [intervalDomainLift,
        dif_pos (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 from ⟨le_rfl, zero_le_one⟩)]
      exact congrArg (u t) (Subtype.ext hx10.symm)
    have hhi : ∀ y ∈ Icc (0 : ℝ) 1,
        intervalDomainLift (u t) y ≤ intervalDomainLift (u t) 0 := by
      intro y hy
      rw [hlift0, intervalDomainLift, dif_pos hy]
      exact hmax ⟨y, hy⟩
    have hb := intervalDomainM_rectangle_boundary_left_max_slope_with_weight
      q hq (hweight 0 ⟨le_rfl, zero_le_one⟩) hχ hsol ht huMin hlo hhi
    have htd : intervalDomain.timeDeriv u t x =
        deriv (fun r => intervalDomainLift (u r) 0) t := by
      change deriv (fun s => u s x) t =
        deriv (fun r => intervalDomainLift (u r) 0) t
      congr 1
      funext r
      rw [intervalDomainLift,
        dif_pos (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 from ⟨le_rfl, zero_le_one⟩)]
      exact (congrArg (u r) (Subtype.ext hx10.symm)).symm
    rw [hx10, htd]
    exact hb
/-- Weighted rectangle lower slope at any attained closed-interval spatial
minimum, faithful `u^m` flux. -/
theorem intervalDomainM_rectangle_min_slope_of_argmin_with_weight
    {p : CM2Params} {T t uMax : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ} {x : intervalDomainPoint}
    (q : ℝ) (hq : 0 ≤ q)
    (hweight : ∀ y ∈ Icc (0 : ℝ) 1,
      (1 + intervalDomainLift (v t) y) ^ (-p.β) ≤ q)
    (hχ : 0 ≤ p.χ₀)
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht : t ∈ Ioo (0 : ℝ) T)
    (hmin : ∀ y, u t x ≤ u t y)
    (hhi : ∀ y ∈ Icc (0 : ℝ) 1,
      intervalDomainLift (u t) y ≤ uMax) :
    -p.χ₀ * q * (intervalDomainLift (u t) x.1) ^ p.m *
          (p.ν * (uMax ^ p.γ -
            (intervalDomainLift (u t) x.1) ^ p.γ)) +
        intervalDomainLift (u t) x.1 *
          (p.a - p.b * (intervalDomainLift (u t) x.1) ^ p.α) ≤
      intervalDomain.timeDeriv u t x := by
  rcases lt_or_eq_of_le x.2.1 with hx0 | hx0
  · rcases lt_or_eq_of_le x.2.2 with hx1 | hx1
    · exact intervalDomainM_rectangle_interior_min_slope_with_weight
        q hq (hweight x.1 x.2) hχ hsol ht ⟨hx0, hx1⟩ hmin hhi
    · have hx11 : x.1 = 1 := hx1
      have hlift1 : intervalDomainLift (u t) 1 = u t x := by
        rw [intervalDomainLift,
          dif_pos (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 from ⟨zero_le_one, le_rfl⟩)]
        exact congrArg (u t) (Subtype.ext hx11.symm)
      have hlo : ∀ y ∈ Icc (0 : ℝ) 1,
          intervalDomainLift (u t) 1 ≤ intervalDomainLift (u t) y := by
        intro y hy
        rw [hlift1, intervalDomainLift, dif_pos hy]
        exact hmin ⟨y, hy⟩
      have hb := intervalDomainM_rectangle_boundary_right_min_slope_with_weight
        q hq (hweight 1 ⟨zero_le_one, le_rfl⟩) hχ hsol ht hlo hhi
      have htd : intervalDomain.timeDeriv u t x =
          deriv (fun r => intervalDomainLift (u r) 1) t := by
        change deriv (fun s => u s x) t =
          deriv (fun r => intervalDomainLift (u r) 1) t
        congr 1
        funext r
        rw [intervalDomainLift,
          dif_pos (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 from ⟨zero_le_one, le_rfl⟩)]
        exact (congrArg (u r) (Subtype.ext hx11.symm)).symm
      rw [hx11, htd]
      exact hb
  · have hx10 : x.1 = 0 := hx0.symm
    have hlift0 : intervalDomainLift (u t) 0 = u t x := by
      rw [intervalDomainLift,
        dif_pos (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 from ⟨le_rfl, zero_le_one⟩)]
      exact congrArg (u t) (Subtype.ext hx10.symm)
    have hlo : ∀ y ∈ Icc (0 : ℝ) 1,
        intervalDomainLift (u t) 0 ≤ intervalDomainLift (u t) y := by
      intro y hy
      rw [hlift0, intervalDomainLift, dif_pos hy]
      exact hmin ⟨y, hy⟩
    have hb := intervalDomainM_rectangle_boundary_left_min_slope_with_weight
      q hq (hweight 0 ⟨le_rfl, zero_le_one⟩) hχ hsol ht hlo hhi
    have htd : intervalDomain.timeDeriv u t x =
        deriv (fun r => intervalDomainLift (u r) 0) t := by
      change deriv (fun s => u s x) t =
        deriv (fun r => intervalDomainLift (u r) 0) t
      congr 1
      funext r
      rw [intervalDomainLift,
        dif_pos (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 from ⟨le_rfl, zero_le_one⟩)]
      exact (congrArg (u r) (Subtype.ext hx10.symm)).symm
    rw [hx10, htd]
    exact hb
end
end Chemotaxis.Paper3
end

section
open Chemotaxis.Paper2
open Filter Set Topology
open Chemotaxis.IntervalDomain Chemotaxis.Paper2
open Chemotaxis.MinPersistenceAtoms Chemotaxis.MaxPrincipleAtoms
namespace Chemotaxis.Paper3
noncomputable section
/-- The equilibrium lies between the two clamped envelopes. -/
theorem intervalDomain_clampedLower_le_equilibrium_le_clampedUpper
    (uStar : ℝ) (u : ℝ → intervalDomainPoint → ℝ) (t : ℝ) :
    intervalDomain_clampedLower uStar u t ≤ uStar ∧
      uStar ≤ intervalDomain_clampedUpper uStar u t := by
  exact ⟨min_le_left _ _, le_max_left _ _⟩
end
end Chemotaxis.Paper3
end

section
open Chemotaxis.Paper2
open Filter Set Topology
open Chemotaxis.IntervalDomain Chemotaxis.Paper2
open Chemotaxis.MinPersistenceAtoms Chemotaxis.MaxPrincipleAtoms
namespace Chemotaxis.Paper3
noncomputable section
/-- General-`m` slice-minimum positivity (the `sliceMin_pos_of_solution`
analogue for the faithful equation; regularity-only). -/
theorem intervalDomainM_sliceMin_pos_of_solution
    {p : CM2Params} {T t : ℝ} {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) :
    0 < sInf (intervalDomainLift (u t) '' Set.Icc (0:ℝ) 1) := by
  have hslice_cont : ContinuousOn (intervalDomainLift (u t)) (Set.Icc (0:ℝ) 1) := by
    obtain ⟨_, _, _, _, h7, _, _⟩ := hsol.regularity
    exact (h7 t ⟨ht0, htT⟩).1.1.continuousOn
  have himg : IsCompact (intervalDomainLift (u t) '' Set.Icc (0:ℝ) 1) :=
    isCompact_Icc.image_of_continuousOn hslice_cont
  have hne : (intervalDomainLift (u t) '' Set.Icc (0:ℝ) 1).Nonempty :=
    ⟨intervalDomainLift (u t) 0,
      Set.mem_image_of_mem _ (Set.left_mem_Icc.mpr zero_le_one)⟩
  obtain ⟨x0, hx0_mem, hx0_eq⟩ := himg.sInf_mem hne
  rw [← hx0_eq, intervalDomainLift, dif_pos hx0_mem]
  exact hsol.u_pos_prime ht0 htT
/-- Every envelope choice is positive at a positive classical time. -/
theorem intervalDomainM_equilibriumChoiceValue_pos
    {p : CM2Params} {T t uStar : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (huStar : 0 < uStar)
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht : t ∈ Ioo (0 : ℝ) T) :
    ∀ q : intervalRectangleEnvelopeChoice,
      0 < intervalDomain_equilibriumChoiceValue uStar u t q := by
  rintro (z | x)
  · simpa using huStar
  · simpa using hsol.u_pos_prime ht.1 ht.2
/-- The clamped lower envelope stays strictly positive on every classical
positive-time slice. -/
theorem intervalDomainM_clampedLower_pos
    {p : CM2Params} {T t uStar : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (huStar : 0 < uStar)
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht : t ∈ Ioo (0 : ℝ) T) :
    0 < intervalDomain_clampedLower uStar u t := by
  rw [intervalDomain_clampedLower]
  exact lt_min huStar (intervalDomainM_sliceMin_pos_of_solution hsol ht.1 ht.2)
/-- The clamped logarithmic gap is nonnegative on a positive classical slice. -/
theorem intervalDomainM_rectangleLogGap_nonneg
    {p : CM2Params} {T t uStar : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (huStar : 0 < uStar)
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht : t ∈ Ioo (0 : ℝ) T) :
    0 ≤ intervalDomain_rectangleLogGap uStar u t := by
  have hlo : 0 < intervalDomain_clampedLower uStar u t :=
    intervalDomainM_clampedLower_pos huStar hsol ht
  have horder : intervalDomain_clampedLower uStar u t ≤
      intervalDomain_clampedUpper uStar u t :=
    (intervalDomain_clampedLower_le_equilibrium_le_clampedUpper
      uStar u t).1.trans
      (intervalDomain_clampedLower_le_equilibrium_le_clampedUpper
        uStar u t).2
  have hlog := Real.log_le_log hlo horder
  simpa [intervalDomain_rectangleLogGap] using sub_nonneg.mpr hlog
/-- Every equilibrium/spatial choice lies between the clamped envelopes. -/
theorem intervalDomainM_equilibriumChoiceValue_mem_clamped
    {p : CM2Params} {T t uStar : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht : t ∈ Ioo (0 : ℝ) T) :
    ∀ q : intervalRectangleEnvelopeChoice,
      intervalDomain_clampedLower uStar u t ≤
          intervalDomain_equilibriumChoiceValue uStar u t q ∧
        intervalDomain_equilibriumChoiceValue uStar u t q ≤
          intervalDomain_clampedUpper uStar u t := by
  obtain ⟨_, _, _, _, hclosed, _, _⟩ := hsol.regularity
  have hslice : ContinuousOn (intervalDomainLift (u t)) (Icc (0 : ℝ) 1) :=
    (hclosed t ht).1.1.continuousOn
  have himg : IsCompact
      (intervalDomainLift (u t) '' Icc (0 : ℝ) 1) :=
    isCompact_Icc.image_of_continuousOn hslice
  rintro (z | x)
  · exact intervalDomain_clampedLower_le_equilibrium_le_clampedUpper
      uStar u t
  · have hmem : intervalDomainLift (u t) x.1 ∈
        intervalDomainLift (u t) '' Icc (0 : ℝ) 1 :=
      Set.mem_image_of_mem _ x.2
    have hlift : intervalDomainLift (u t) x.1 = u t x :=
      intervalDomainLift_coe_apply (u t) x
    constructor
    · exact (min_le_right uStar _).trans
        (by simpa [hlift] using csInf_le himg.bddBelow hmem)
    · have hle : u t x ≤
          sSup (intervalDomainLift (u t) '' Icc (0 : ℝ) 1) := by
        simpa [hlift] using le_csSup himg.bddAbove hmem
      exact hle.trans (le_max_right uStar _)
/-- The clamped upper envelope is realized by one compact envelope choice. -/
theorem intervalDomainM_exists_choiceValue_eq_clampedUpper
    {p : CM2Params} {T t uStar : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht : t ∈ Ioo (0 : ℝ) T) :
    ∃ q : intervalRectangleEnvelopeChoice,
      intervalDomain_equilibriumChoiceValue uStar u t q =
        intervalDomain_clampedUpper uStar u t := by
  obtain ⟨_, _, _, _, hclosed, _, _⟩ := hsol.regularity
  have hslice : ContinuousOn (intervalDomainLift (u t)) (Icc (0 : ℝ) 1) :=
    (hclosed t ht).1.1.continuousOn
  have himg : IsCompact
      (intervalDomainLift (u t) '' Icc (0 : ℝ) 1) :=
    isCompact_Icc.image_of_continuousOn hslice
  have hne : (intervalDomainLift (u t) '' Icc (0 : ℝ) 1).Nonempty :=
    (nonempty_Icc.mpr zero_le_one).image _
  by_cases hle : uStar ≤ sSup (intervalDomainLift (u t) '' Icc (0 : ℝ) 1)
  · obtain ⟨y, hy, hyeq⟩ := himg.sSup_mem hne
    let x : intervalDomainPoint := ⟨y, hy⟩
    refine ⟨Sum.inr x, ?_⟩
    rw [intervalDomain_equilibriumChoiceValue_inr,
      intervalDomain_clampedUpper, max_eq_right hle]
    simpa [x, intervalDomainLift, hy] using hyeq
  · refine ⟨Sum.inl (), ?_⟩
    rw [intervalDomain_equilibriumChoiceValue_inl,
      intervalDomain_clampedUpper,
      max_eq_left (le_of_not_ge hle)]
/-- The clamped lower envelope is realized by one compact envelope choice. -/
theorem intervalDomainM_exists_choiceValue_eq_clampedLower
    {p : CM2Params} {T t uStar : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht : t ∈ Ioo (0 : ℝ) T) :
    ∃ q : intervalRectangleEnvelopeChoice,
      intervalDomain_equilibriumChoiceValue uStar u t q =
        intervalDomain_clampedLower uStar u t := by
  obtain ⟨_, _, _, _, hclosed, _, _⟩ := hsol.regularity
  have hslice : ContinuousOn (intervalDomainLift (u t)) (Icc (0 : ℝ) 1) :=
    (hclosed t ht).1.1.continuousOn
  have himg : IsCompact
      (intervalDomainLift (u t) '' Icc (0 : ℝ) 1) :=
    isCompact_Icc.image_of_continuousOn hslice
  have hne : (intervalDomainLift (u t) '' Icc (0 : ℝ) 1).Nonempty :=
    (nonempty_Icc.mpr zero_le_one).image _
  by_cases hle : sInf (intervalDomainLift (u t) '' Icc (0 : ℝ) 1) ≤ uStar
  · obtain ⟨y, hy, hyeq⟩ := himg.sInf_mem hne
    let x : intervalDomainPoint := ⟨y, hy⟩
    refine ⟨Sum.inr x, ?_⟩
    rw [intervalDomain_equilibriumChoiceValue_inr,
      intervalDomain_clampedLower, min_eq_right hle]
    simpa [x, intervalDomainLift, hy] using hyeq
  · refine ⟨Sum.inl (), ?_⟩
    rw [intervalDomain_equilibriumChoiceValue_inl,
      intervalDomain_clampedLower,
      min_eq_left (le_of_not_ge hle)]
/-- The compact-choice maximum is exactly the clamped logarithmic gap. -/
theorem intervalDomainM_rectangleLogGapChoice_sSup_eq
    {p : CM2Params} {T t uStar : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (huStar : 0 < uStar)
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht : t ∈ Ioo (0 : ℝ) T) :
    sSup (intervalDomain_rectangleLogGapChoice uStar u t ''
        (Set.univ : Set intervalRectangleGapChoice)) =
      intervalDomain_rectangleLogGap uStar u t := by
  obtain ⟨qhi, hqhi⟩ :=
    intervalDomainM_exists_choiceValue_eq_clampedUpper
      (uStar := uStar) hsol ht
  obtain ⟨qlo, hqlo⟩ :=
    intervalDomainM_exists_choiceValue_eq_clampedLower
      (uStar := uStar) hsol ht
  let qstar : intervalRectangleGapChoice := (qhi, qlo)
  have hqstar : intervalDomain_rectangleLogGapChoice uStar u t qstar =
      intervalDomain_rectangleLogGap uStar u t := by
    simp [qstar, intervalDomain_rectangleLogGapChoice,
      intervalDomain_rectangleLogGap, hqhi, hqlo]
  have hall : ∀ q : intervalRectangleGapChoice,
      intervalDomain_rectangleLogGapChoice uStar u t q ≤
        intervalDomain_rectangleLogGap uStar u t := by
    intro q
    have hbhi := (intervalDomainM_equilibriumChoiceValue_mem_clamped
      (uStar := uStar) hsol ht q.1).2
    have hblo := (intervalDomainM_equilibriumChoiceValue_mem_clamped
      (uStar := uStar) hsol ht q.2).1
    have hvhi := intervalDomainM_equilibriumChoiceValue_pos huStar hsol ht q.1
    have hlo := intervalDomainM_clampedLower_pos huStar hsol ht
    have hloghi := Real.log_le_log hvhi hbhi
    have hloglo := Real.log_le_log hlo hblo
    simp only [intervalDomain_rectangleLogGapChoice,
      intervalDomain_rectangleLogGap]
    linarith
  have hmem : intervalDomain_rectangleLogGapChoice uStar u t qstar ∈
      intervalDomain_rectangleLogGapChoice uStar u t ''
        (Set.univ : Set intervalRectangleGapChoice) :=
    Set.mem_image_of_mem _ (Set.mem_univ qstar)
  have hbdd : BddAbove
      (intervalDomain_rectangleLogGapChoice uStar u t ''
        (Set.univ : Set intervalRectangleGapChoice)) :=
    ⟨intervalDomain_rectangleLogGap uStar u t, by
      rintro _ ⟨q, _, rfl⟩
      exact hall q⟩
  apply le_antisymm
  · apply csSup_le ⟨_, hmem⟩
    rintro _ ⟨q, _, rfl⟩
    exact hall q
  · rw [← hqstar]
    exact le_csSup hbdd hmem
/-- An exact maximizer of the logarithmic choice spread realizes both clamped
envelopes separately. -/
theorem intervalDomainM_rectangleLogGapChoice_argmax_values
    {p : CM2Params} {T t uStar : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (huStar : 0 < uStar)
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht : t ∈ Ioo (0 : ℝ) T)
    (q : intervalRectangleGapChoice)
    (harg : intervalDomain_rectangleLogGapChoice uStar u t q =
      sSup (intervalDomain_rectangleLogGapChoice uStar u t ''
        (Set.univ : Set intervalRectangleGapChoice))) :
    intervalDomain_equilibriumChoiceValue uStar u t q.1 =
        intervalDomain_clampedUpper uStar u t ∧
      intervalDomain_equilibriumChoiceValue uStar u t q.2 =
        intervalDomain_clampedLower uStar u t := by
  rw [intervalDomainM_rectangleLogGapChoice_sSup_eq huStar hsol ht] at harg
  have htopBound := (intervalDomainM_equilibriumChoiceValue_mem_clamped
    (uStar := uStar) hsol ht q.1).2
  have hbotBound := (intervalDomainM_equilibriumChoiceValue_mem_clamped
    (uStar := uStar) hsol ht q.2).1
  have htopPos := intervalDomainM_equilibriumChoiceValue_pos
    huStar hsol ht q.1
  have hbotPos := intervalDomainM_equilibriumChoiceValue_pos
    huStar hsol ht q.2
  have hloPos := intervalDomainM_clampedLower_pos huStar hsol ht
  have hhiPos : 0 < intervalDomain_clampedUpper uStar u t :=
    huStar.trans_le
      (intervalDomain_clampedLower_le_equilibrium_le_clampedUpper
        uStar u t).2
  have htopLog : Real.log
        (intervalDomain_equilibriumChoiceValue uStar u t q.1) ≤
      Real.log (intervalDomain_clampedUpper uStar u t) :=
    Real.log_le_log htopPos htopBound
  have hbotLog : Real.log (intervalDomain_clampedLower uStar u t) ≤
      Real.log (intervalDomain_equilibriumChoiceValue uStar u t q.2) :=
    Real.log_le_log hloPos hbotBound
  have htopLogEq : Real.log
        (intervalDomain_equilibriumChoiceValue uStar u t q.1) =
      Real.log (intervalDomain_clampedUpper uStar u t) := by
    unfold intervalDomain_rectangleLogGapChoice
      intervalDomain_rectangleLogGap at harg
    linarith
  have hbotLogEq : Real.log
        (intervalDomain_equilibriumChoiceValue uStar u t q.2) =
      Real.log (intervalDomain_clampedLower uStar u t) := by
    unfold intervalDomain_rectangleLogGapChoice
      intervalDomain_rectangleLogGap at harg
    linarith
  constructor
  · have he := congrArg Real.exp htopLogEq
    simpa [Real.exp_log htopPos, Real.exp_log hhiPos] using he
  · have he := congrArg Real.exp hbotLogEq
    simpa [Real.exp_log hbotPos, Real.exp_log hloPos] using he
/-- A clamped upper maximizer obeys the weighted logarithmic rectangle
field whenever both signal sensitivity weights are uniformly bounded by
`q` on the slice. -/
theorem intervalDomainM_rectangle_clampedUpper_logSlope_with_weight
    {p : CM2Params} {T t q uStar : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hq : 0 ≤ q)
    (hweight : ∀ y ∈ Icc (0 : ℝ) 1,
      (1 + intervalDomainLift (v t) y) ^ (-p.β) ≤ q)
    (hweightOne : ∀ y ∈ Icc (0 : ℝ) 1,
      (1 + intervalDomainLift (v t) y) ^ (-p.β - 1) ≤ q)
    (hχ : 0 ≤ p.χ₀) (huStar : 0 < uStar)
    (heq : p.a - p.b * uStar ^ p.α = 0)
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht : t ∈ Ioo (0 : ℝ) T)
    (choice : intervalRectangleEnvelopeChoice)
    (hchoice : intervalDomain_equilibriumChoiceValue uStar u t choice =
      intervalDomain_clampedUpper uStar u t) :
    intervalDomain_equilibriumChoiceSlope u t choice /
        intervalDomain_equilibriumChoiceValue uStar u t choice ≤
      intervalDomainM_rectangleUpperLogSlopeBound_with_weight
        p q uStar u t := by
  let U := intervalDomain_clampedUpper uStar u t
  let L := intervalDomain_clampedLower uStar u t
  have hLpos : 0 < L := intervalDomainM_clampedLower_pos huStar hsol ht
  have hUpos : 0 < U := huStar.trans_le
    (intervalDomain_clampedLower_le_equilibrium_le_clampedUpper
      uStar u t).2
  have hLU : L ≤ U :=
    (intervalDomain_clampedLower_le_equilibrium_le_clampedUpper
      uStar u t).1.trans
      (intervalDomain_clampedLower_le_equilibrium_le_clampedUpper
        uStar u t).2
  have hpow : L ^ p.γ ≤ U ^ p.γ :=
    Real.rpow_le_rpow hLpos.le hLU p.hγ.le
  have hD : 0 ≤ p.ν * (U ^ p.γ - L ^ p.γ) :=
    mul_nonneg p.hν.le (sub_nonneg.mpr hpow)
  have hUmp : 0 ≤ U ^ (p.m - 1) := (Real.rpow_pos_of_pos hUpos _).le
  have hUpow : U * U ^ (p.m - 1) = U ^ p.m := by
    have hh := Real.rpow_add hUpos 1 (p.m - 1)
    rw [Real.rpow_one] at hh
    rw [← hh]; congr 1; ring
  rcases choice with z | x
  · have hUeq : uStar = U := by simpa [U] using hchoice
    simp only [intervalDomain_equilibriumChoiceSlope,
      intervalDomain_equilibriumChoiceValue, zero_div]
    rw [intervalDomainM_rectangleUpperLogSlopeBound_with_weight]
    change 0 ≤ p.a - p.b * U ^ p.α +
      p.χ₀ * q * U ^ (p.m - 1) * (p.ν * (U ^ p.γ - L ^ p.γ) +
        p.β * (unitIntervalResolverGradientOscillationConstant p *
          (p.ν * (U ^ p.γ - L ^ p.γ))) ^ 2)
    have hreactU : p.a - p.b * U ^ p.α = 0 := by
      rw [← hUeq]
      exact heq
    rw [hreactU]
    have hchem : 0 ≤ p.ν * (U ^ p.γ - L ^ p.γ) +
        p.β * (unitIntervalResolverGradientOscillationConstant p *
          (p.ν * (U ^ p.γ - L ^ p.γ))) ^ 2 :=
      add_nonneg hD (mul_nonneg p.hβ (sq_nonneg _))
    have := mul_nonneg (mul_nonneg (mul_nonneg hχ hq) hUmp) hchem
    linarith
  · have hxU : u t x = U := by simpa [U] using hchoice
    have hmax : ∀ y, u t y ≤ u t x := by
      intro y
      have hy := (intervalDomainM_equilibriumChoiceValue_mem_clamped
        (uStar := uStar) hsol ht (Sum.inr y)).2
      simpa [U, hxU] using hy
    have hlo : ∀ y ∈ Icc (0 : ℝ) 1,
        L ≤ intervalDomainLift (u t) y := by
      intro y hy
      let yp : intervalDomainPoint := ⟨y, hy⟩
      have hb := (intervalDomainM_equilibriumChoiceValue_mem_clamped
        (uStar := uStar) hsol ht (Sum.inr yp)).1
      simpa [L, yp, intervalDomainLift, hy] using hb
    have hslope := intervalDomainM_rectangle_max_slope_of_argmax_with_weight
      q hq hweight hweightOne hχ hsol ht hLpos.le hmax hlo
    have hxLift : intervalDomainLift (u t) x.1 = U := by
      simp [intervalDomainLift, hxU]
    rw [hxLift] at hslope
    have hslope' : deriv (fun s => u s x) t ≤
        U * (p.a - p.b * U ^ p.α +
          p.χ₀ * q * U ^ (p.m - 1) * (p.ν * (U ^ p.γ - L ^ p.γ) +
            p.β * (unitIntervalResolverGradientOscillationConstant p *
              (p.ν * (U ^ p.γ - L ^ p.γ))) ^ 2)) := by
      have h : intervalDomainM.timeDeriv u t x ≤ _ := hslope
      refine h.trans_eq ?_
      rw [← hUpow]; ring
    simp only [intervalDomain_equilibriumChoiceSlope,
      intervalDomain_equilibriumChoiceValue]
    rw [hxU]
    rw [intervalDomainM_rectangleUpperLogSlopeBound_with_weight]
    change deriv (fun s => u s x) t / U ≤
      p.a - p.b * U ^ p.α +
        p.χ₀ * q * U ^ (p.m - 1) * (p.ν * (U ^ p.γ - L ^ p.γ) +
          p.β * (unitIntervalResolverGradientOscillationConstant p *
            (p.ν * (U ^ p.γ - L ^ p.γ))) ^ 2)
    rw [div_le_iff₀ hUpos]
    simpa [mul_comm] using hslope'
/-- A clamped lower minimizer obeys the weighted logarithmic rectangle
field under the same sensitivity-weight bound. -/
theorem intervalDomainM_rectangle_clampedLower_logSlope_with_weight
    {p : CM2Params} {T t q uStar : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hq : 0 ≤ q)
    (hweight : ∀ y ∈ Icc (0 : ℝ) 1,
      (1 + intervalDomainLift (v t) y) ^ (-p.β) ≤ q)
    (hχ : 0 ≤ p.χ₀) (huStar : 0 < uStar)
    (heq : p.a - p.b * uStar ^ p.α = 0)
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht : t ∈ Ioo (0 : ℝ) T)
    (choice : intervalRectangleEnvelopeChoice)
    (hchoice : intervalDomain_equilibriumChoiceValue uStar u t choice =
      intervalDomain_clampedLower uStar u t) :
    intervalDomainM_rectangleLowerLogSlopeBound_with_weight p q uStar u t ≤
      intervalDomain_equilibriumChoiceSlope u t choice /
        intervalDomain_equilibriumChoiceValue uStar u t choice := by
  let U := intervalDomain_clampedUpper uStar u t
  let L := intervalDomain_clampedLower uStar u t
  have hLpos : 0 < L := intervalDomainM_clampedLower_pos huStar hsol ht
  have hUpos : 0 < U := huStar.trans_le
    (intervalDomain_clampedLower_le_equilibrium_le_clampedUpper
      uStar u t).2
  have hLU : L ≤ U :=
    (intervalDomain_clampedLower_le_equilibrium_le_clampedUpper
      uStar u t).1.trans
      (intervalDomain_clampedLower_le_equilibrium_le_clampedUpper
        uStar u t).2
  have hpow : L ^ p.γ ≤ U ^ p.γ :=
    Real.rpow_le_rpow hLpos.le hLU p.hγ.le
  have hD : 0 ≤ p.ν * (U ^ p.γ - L ^ p.γ) :=
    mul_nonneg p.hν.le (sub_nonneg.mpr hpow)
  have hLmp : 0 ≤ L ^ (p.m - 1) := (Real.rpow_pos_of_pos hLpos _).le
  have hLpow : L * L ^ (p.m - 1) = L ^ p.m := by
    have hh := Real.rpow_add hLpos 1 (p.m - 1)
    rw [Real.rpow_one] at hh
    rw [← hh]; congr 1; ring
  rcases choice with z | x
  · have hLeq : uStar = L := by simpa [L] using hchoice
    simp only [intervalDomain_equilibriumChoiceSlope,
      intervalDomain_equilibriumChoiceValue, zero_div]
    rw [intervalDomainM_rectangleLowerLogSlopeBound_with_weight]
    change (-p.χ₀ * q) * L ^ (p.m - 1) * p.ν * (U ^ p.γ - L ^ p.γ) +
      p.a - p.b * L ^ p.α ≤ 0
    have hreactL : p.a - p.b * L ^ p.α = 0 := by
      rw [← hLeq]
      exact heq
    have hneg : (-p.χ₀ * q) * L ^ (p.m - 1) *
        (p.ν * (U ^ p.γ - L ^ p.γ)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hχ) hq) hLmp) hD
    nlinarith [hreactL, hneg]
  · have hxL : u t x = L := by simpa [L] using hchoice
    have hmin : ∀ y, u t x ≤ u t y := by
      intro y
      have hy := (intervalDomainM_equilibriumChoiceValue_mem_clamped
        (uStar := uStar) hsol ht (Sum.inr y)).1
      simpa [L, hxL] using hy
    have hhi : ∀ y ∈ Icc (0 : ℝ) 1,
        intervalDomainLift (u t) y ≤ U := by
      intro y hy
      let yp : intervalDomainPoint := ⟨y, hy⟩
      have hb := (intervalDomainM_equilibriumChoiceValue_mem_clamped
        (uStar := uStar) hsol ht (Sum.inr yp)).2
      simpa [U, yp, intervalDomainLift, hy] using hb
    have hslope := intervalDomainM_rectangle_min_slope_of_argmin_with_weight
      q hq hweight hχ hsol ht hmin hhi
    have hxLift : intervalDomainLift (u t) x.1 = L := by
      simp [intervalDomainLift, hxL]
    rw [hxLift] at hslope
    have hslope' :
        L * ((-p.χ₀ * q) * L ^ (p.m - 1) * p.ν * (U ^ p.γ - L ^ p.γ) +
          p.a - p.b * L ^ p.α) ≤ deriv (fun s => u s x) t := by
      have h : _ ≤ intervalDomainM.timeDeriv u t x := hslope
      refine h.trans_eq' ?_
      rw [← hLpow]; ring
    simp only [intervalDomain_equilibriumChoiceSlope,
      intervalDomain_equilibriumChoiceValue]
    rw [hxL]
    rw [intervalDomainM_rectangleLowerLogSlopeBound_with_weight]
    change (-p.χ₀ * q) * L ^ (p.m - 1) * p.ν * (U ^ p.γ - L ^ p.γ) +
        p.a - p.b * L ^ p.α ≤ deriv (fun s => u s x) t / L
    rw [le_div_iff₀ hLpos]
    simpa [mul_comm] using hslope'
/-- Expanded physical form of the weighted general-`m` log-gap vector field. -/
theorem intervalDomainM_rectangleLogGapSlopeBound_with_weight_eq
    (p : CM2Params) (q uStar : ℝ)
    (u : ℝ → intervalDomainPoint → ℝ) (t : ℝ) :
    intervalDomainM_rectangleLogGapSlopeBound_with_weight p q uStar u t =
      let U := intervalDomain_clampedUpper uStar u t
      let L := intervalDomain_clampedLower uStar u t
      p.χ₀ * q * p.ν * (U ^ p.γ - L ^ p.γ) *
          (U ^ (p.m - 1) + L ^ (p.m - 1)) +
        p.χ₀ * q * p.β * U ^ (p.m - 1) *
          (unitIntervalResolverGradientOscillationConstant p *
            (p.ν * (U ^ p.γ - L ^ p.γ))) ^ 2 -
        p.b * (U ^ p.α - L ^ p.α) := by
  unfold intervalDomainM_rectangleLogGapSlopeBound_with_weight
    intervalDomainM_rectangleUpperLogSlopeBound_with_weight
    intervalDomainM_rectangleLowerLogSlopeBound_with_weight
  ring
/-- Continuity of the clamped logarithmic gap on every closed positive-time
window. -/
theorem intervalDomainM_rectangleLogGap_continuousOn
    {p : CM2Params} {T a b uStar : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (huStar : 0 < uStar)
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (hab : Icc a b ⊆ Ioo (0 : ℝ) T) :
    ContinuousOn (intervalDomain_rectangleLogGap uStar u) (Icc a b) := by
  obtain ⟨_, _, _, _, _, _, hjoint⟩ := hsol.regularity
  have hFab : ContinuousOn
      (Function.uncurry (fun t y => intervalDomainLift (u t) y))
      (Icc a b ×ˢ Icc (0 : ℝ) 1) :=
    hjoint.1.mono (Set.prod_mono hab (le_refl _))
  have hmax : ContinuousOn
      (fun t => sSup (intervalDomainLift (u t) '' Icc (0 : ℝ) 1))
      (Icc a b) := sliceMax_continuousOn hFab
  have hmin : ContinuousOn
      (fun t => sInf (intervalDomainLift (u t) '' Icc (0 : ℝ) 1))
      (Icc a b) := sliceMin_continuousOn hFab
  have hupper : ContinuousOn (intervalDomain_clampedUpper uStar u)
      (Icc a b) := by
    intro t ht
    exact (continuousWithinAt_const.max (hmax t ht))
  have hlower : ContinuousOn (intervalDomain_clampedLower uStar u)
      (Icc a b) := by
    intro t ht
    exact (continuousWithinAt_const.min (hmin t ht))
  have hupperLog := hupper.log (fun t ht => ne_of_gt
    (huStar.trans_le
      (intervalDomain_clampedLower_le_equilibrium_le_clampedUpper
        uStar u t).2))
  have hlowerLog := hlower.log (fun t ht => ne_of_gt
    (intervalDomainM_clampedLower_pos huStar hsol (hab ht)))
  exact hupperLog.sub hlowerLog
/-- Exact derivative of one equilibrium/spatial envelope choice. -/
theorem intervalDomainM_equilibriumChoiceValue_hasDerivAt
    {p : CM2Params} {T t uStar : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht : t ∈ Ioo (0 : ℝ) T) :
    ∀ q : intervalRectangleEnvelopeChoice,
      HasDerivAt
        (fun s => intervalDomain_equilibriumChoiceValue uStar u s q)
        (intervalDomain_equilibriumChoiceSlope u t q) t := by
  obtain ⟨_, htime, _, _, _, _, _⟩ := hsol.regularity
  rintro (z | x)
  · simpa [intervalDomain_equilibriumChoiceValue,
      intervalDomain_equilibriumChoiceSlope] using
      (hasDerivAt_const (x := t) (c := uStar))
  · simpa [intervalDomain_equilibriumChoiceValue,
      intervalDomain_equilibriumChoiceSlope] using
      ((htime x t ht).1.1.hasDerivAt)
/-- Exact derivative of the logarithmic choice spread. -/
theorem intervalDomainM_rectangleLogGapChoice_hasDerivAt
    {p : CM2Params} {T t uStar : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (huStar : 0 < uStar)
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht : t ∈ Ioo (0 : ℝ) T)
    (q : intervalRectangleGapChoice) :
    HasDerivAt
      (fun s => intervalDomain_rectangleLogGapChoice uStar u s q)
      (intervalDomain_rectangleLogGapChoiceSlope uStar u t q) t := by
  have htop := intervalDomainM_equilibriumChoiceValue_hasDerivAt
    (uStar := uStar) hsol ht q.1
  have hbot := intervalDomainM_equilibriumChoiceValue_hasDerivAt
    (uStar := uStar) hsol ht q.2
  have htop0 := ne_of_gt
    (intervalDomainM_equilibriumChoiceValue_pos huStar hsol ht q.1)
  have hbot0 := ne_of_gt
    (intervalDomainM_equilibriumChoiceValue_pos huStar hsol ht q.2)
  exact (htop.log htop0).sub (hbot.log hbot0)
/-- The `deriv` selected by Lean is the explicit logarithmic choice slope. -/
theorem intervalDomainM_rectangleLogGapChoice_deriv_eq
    {p : CM2Params} {T t uStar : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (huStar : 0 < uStar)
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht : t ∈ Ioo (0 : ℝ) T)
    (q : intervalRectangleGapChoice) :
    deriv (fun s => intervalDomain_rectangleLogGapChoice uStar u s q) t =
      intervalDomain_rectangleLogGapChoiceSlope uStar u t q :=
  (intervalDomainM_rectangleLogGapChoice_hasDerivAt
    huStar hsol ht q).deriv
/-- Every exact compact-choice maximizer obeys the weighted combined
logarithmic-gap slope bound. -/
theorem intervalDomainM_rectangleLogGapChoice_argmax_slope_with_weight
    {p : CM2Params} {T t q uStar : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hq : 0 ≤ q)
    (hweight : ∀ y ∈ Icc (0 : ℝ) 1,
      (1 + intervalDomainLift (v t) y) ^ (-p.β) ≤ q)
    (hweightOne : ∀ y ∈ Icc (0 : ℝ) 1,
      (1 + intervalDomainLift (v t) y) ^ (-p.β - 1) ≤ q)
    (hχ : 0 ≤ p.χ₀) (huStar : 0 < uStar)
    (heq : p.a - p.b * uStar ^ p.α = 0)
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht : t ∈ Ioo (0 : ℝ) T)
    (choice : intervalRectangleGapChoice)
    (harg : intervalDomain_rectangleLogGapChoice uStar u t choice =
      sSup (intervalDomain_rectangleLogGapChoice uStar u t ''
        (Set.univ : Set intervalRectangleGapChoice))) :
    deriv (fun s => intervalDomain_rectangleLogGapChoice
        uStar u s choice) t ≤
      intervalDomainM_rectangleLogGapSlopeBound_with_weight
        p q uStar u t := by
  have hvals := intervalDomainM_rectangleLogGapChoice_argmax_values
    huStar hsol ht choice harg
  have htop := intervalDomainM_rectangle_clampedUpper_logSlope_with_weight
    hq hweight hweightOne hχ huStar heq hsol ht choice.1 hvals.1
  have hbot := intervalDomainM_rectangle_clampedLower_logSlope_with_weight
    hq hweight hχ huStar heq hsol ht choice.2 hvals.2
  rw [intervalDomainM_rectangleLogGapChoice_deriv_eq
    huStar hsol ht choice]
  unfold intervalDomain_rectangleLogGapChoiceSlope
    intervalDomainM_rectangleLogGapSlopeBound_with_weight
  linarith
/-- Weighted right-upper Dini inequality on a window where both sensitivity
weights admit the same uniform factor `q`. -/
theorem intervalDomainM_rectangleLogGap_dini_with_weight
    {p : CM2Params} {T a b q uStar : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hq : 0 ≤ q)
    (hweight : ∀ s ∈ Icc a b, ∀ y ∈ Icc (0 : ℝ) 1,
      (1 + intervalDomainLift (v s) y) ^ (-p.β) ≤ q)
    (hweightOne : ∀ s ∈ Icc a b, ∀ y ∈ Icc (0 : ℝ) 1,
      (1 + intervalDomainLift (v s) y) ^ (-p.β - 1) ≤ q)
    (hχ : 0 ≤ p.χ₀) (huStar : 0 < uStar)
    (heq : p.a - p.b * uStar ^ p.α = 0)
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (hab : Icc a b ⊆ Ioo (0 : ℝ) T) :
    ∀ x ∈ Ico a b, ∀ r : ℝ,
      intervalDomainM_rectangleLogGapSlopeBound_with_weight
          p q uStar u x < r →
        ∃ᶠ z in nhdsWithin x (Ioi x),
          (z - x)⁻¹ *
            (intervalDomain_rectangleLogGap uStar u z -
              intervalDomain_rectangleLogGap uStar u x) < r := by
  apply intervalDomainM_rectangleLogGap_dini_of_argmax_slope_bound
    (p := p)
      (g := intervalDomainM_rectangleLogGapSlopeBound_with_weight
        p q uStar u) huStar hsol hab
  intro s hs choice harg
  exact intervalDomainM_rectangleLogGapChoice_argmax_slope_with_weight
    hq (hweight s hs) (hweightOne s hs) hχ huStar heq hsol
      (hab hs) choice harg
end
end Chemotaxis.Paper3
end

section
open Chemotaxis.Paper2
open Filter Set Topology
open Chemotaxis.IntervalDomain Chemotaxis.Paper2
namespace Chemotaxis.Paper3
noncomputable section
/-- A positive logarithmic gap between two numbers straddling one forces a
quantitative positive power gap. -/
theorem one_sub_exp_neg_mul_le_rpow_gap_of_straddles_one
    {L U alpha epsilon : ℝ}
    (hL : 0 < L) (hL1 : L ≤ 1) (h1U : 1 ≤ U)
    (halpha : 0 < alpha)
    (hlog : epsilon ≤ Real.log U - Real.log L) :
    1 - Real.exp (-alpha * epsilon) ≤ U ^ alpha - L ^ alpha := by
  let q : ℝ := L / U
  have hU : 0 < U := lt_of_lt_of_le zero_lt_one h1U
  have hq : 0 < q := div_pos hL hU
  have hq1 : q ≤ 1 := (div_le_one hU).2 (hL1.trans h1U)
  have hlogq : Real.log q ≤ -epsilon := by
    rw [Real.log_div hL.ne' hU.ne']
    linarith
  have hqpow : q ^ alpha ≤ Real.exp (-alpha * epsilon) := by
    rw [Real.rpow_def_of_pos hq]
    apply Real.exp_le_exp.mpr
    have hmul := mul_le_mul_of_nonneg_right hlogq halpha.le
    nlinarith
  have hqpow1 : q ^ alpha ≤ 1 :=
    Real.rpow_le_one hq.le hq1 halpha.le
  have hUpow1 : 1 ≤ U ^ alpha :=
    Real.one_le_rpow h1U halpha.le
  have hLfactor : L = U * q := by
    dsimp [q]
    field_simp [hU.ne']
  have hLpow : L ^ alpha = U ^ alpha * q ^ alpha := by
    rw [hLfactor, Real.mul_rpow hU.le hq.le]
  calc
    1 - Real.exp (-alpha * epsilon) ≤ 1 - q ^ alpha := by linarith
    _ ≤ U ^ alpha * (1 - q ^ alpha) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hUpow1)
        (sub_nonneg.mpr hqpow1)]
    _ = U ^ alpha - L ^ alpha := by rw [hLpow]; ring
/-- A uniform negative upper bound in the one-sided Dini condition integrates
to a linear decrease on a compact window. -/
theorem le_sub_mul_of_dini_upper_bound
    {M g : ℝ → ℝ} {a b q t₁ t₂ : ℝ}
    (hcont : ContinuousOn M (Icc a b))
    (hDini : ∀ x ∈ Ico a b, ∀ r : ℝ, g x < r →
      ∃ᶠ z in nhdsWithin x (Ioi x),
        (z - x)⁻¹ * (M z - M x) < r)
    (hg : ∀ x ∈ Ico a b, g x ≤ -q)
    (ht₁ : t₁ ∈ Icc a b) (ht₂ : t₂ ∈ Icc a b)
    (ht : t₁ ≤ t₂) :
    M t₂ ≤ M t₁ - q * (t₂ - t₁) := by
  have hsub : Icc t₁ t₂ ⊆ Icc a b := by
    intro s hs
    exact ⟨ht₁.1.trans hs.1, hs.2.trans ht₂.2⟩
  have hfreq : ∀ x ∈ Ico t₁ t₂, ∀ r : ℝ, -q < r →
      ∃ᶠ z in nhdsWithin x (Ioi x),
        (z - x)⁻¹ * (M z - M x) < r := by
    intro x hx r hr
    have hx' : x ∈ Ico a b :=
      ⟨ht₁.1.trans hx.1, hx.2.trans_le ht₂.2⟩
    exact hDini x hx' r ((hg x hx').trans_lt hr)
  have hbound : ∀ x ∈ Ico t₁ t₂,
      (-q : ℝ) ≤ 0 * M x + -q := by
    intro x hx
    simp
  have hgron := le_gronwallBound_of_liminf_deriv_right_le
    (f := M) (f' := fun _ => -q)
    (δ := M t₁) (K := 0) (ε := -q) (a := t₁) (b := t₂)
    (hcont.mono hsub) hfreq (le_refl _) hbound
  have hlast := hgron t₂ (Set.right_mem_Icc.mpr ht)
  rw [gronwallBound_K0] at hlast
  dsimp at hlast
  linarith
end
end Chemotaxis.Paper3
end

section
open Chemotaxis.Paper2
open Filter Set Topology
open Chemotaxis.IntervalDomain Chemotaxis.Paper2
namespace Chemotaxis.Paper3
noncomputable section
/-- The general-`m` third paper threshold is the positivity condition for the
scalar rectangle damping coefficient (with `u*^(m+γ-1)`). -/
theorem intervalDomainM_strong3_decayCoefficient_pos_of_chi
    (p : CM2Params) (hm : 1 ≤ p.m)
    (ha : 0 < p.a) (hb : 0 < p.b) (chi : ℝ) {M0 : ℝ}
    (hχ : chi < chiStrong3Formula p M0
      (positiveEquilibrium p ⟨ha, hb⟩).1
      (positiveEquilibrium p ⟨ha, hb⟩).2) :
    0 < p.a -
      chi * p.ν * (positiveEquilibrium p ⟨ha, hb⟩).1 ^ (p.m + p.γ - 1) *
        (2 + p.β * (positiveEquilibrium p ⟨ha, hb⟩).2 * M0 ^ 2) := by
  have _ := hm
  set uStar := (positiveEquilibrium p ⟨ha, hb⟩).1 with huStarDef
  set vStar := (positiveEquilibrium p ⟨ha, hb⟩).2 with hvStarDef
  have huStar : 0 < uStar := by
    rw [huStarDef]; exact positiveEquilibrium_fst_pos p ⟨ha, hb⟩
  have hvStar : 0 < vStar := by
    rw [hvStarDef]; exact positiveEquilibrium_snd_pos p ⟨ha, hb⟩
  set A : ℝ := p.ν * uStar ^ (p.m + p.γ - 1) with hADef
  set D : ℝ := 2 + p.β * vStar * M0 ^ 2 with hDDef
  have hA : 0 < A := mul_pos p.hν (Real.rpow_pos_of_pos huStar _)
  have hD : 0 < D := by
    have hnonneg : 0 ≤ p.β * vStar * M0 ^ 2 :=
      mul_nonneg (mul_nonneg p.hβ hvStar.le) (sq_nonneg M0)
    rw [hDDef]; linarith
  have hχ' : chi < p.a / A * (1 / D) := by
    simpa [chiStrong3Formula, huStarDef, hvStarDef, A, D] using hχ
  have hmul : chi * A * D < p.a := by
    calc
      chi * A * D = chi * (A * D) := by ring
      _ < (p.a / A * (1 / D)) * (A * D) :=
        mul_lt_mul_of_pos_right hχ' (mul_pos hA hD)
      _ = p.a := by field_simp [hA.ne', hD.ne']
  rw [hADef, hDDef] at hmul
  nlinarith
/-- Under the general-`m` third exponent condition, the faithful weighted
rectangle vector field is bounded by a strictly negative multiple of the
normalized `α`-power gap.  This is the core `m > 1` absorption step. -/
theorem intervalDomainM_rectangleLogGapSlopeBound_with_weight_le_strong3
    (p : CM2Params) (hm : 1 ≤ p.m)
    (ha : 0 < p.a) (hb : 0 < p.b)
    (hγ : 1 ≤ p.γ)
    (hrel : p.α + 1 ≥ p.m + p.γ +
      (if p.β = 0 then 0 else p.γ))
    (q : ℝ) (hχweightpos : 0 < p.χ₀ * q)
    (hχ : p.χ₀ * q < chiStrong3Formula p
      (unitIntervalNormalizedResolverGradientConstant p)
      (positiveEquilibrium p ⟨ha, hb⟩).1
      (positiveEquilibrium p ⟨ha, hb⟩).2)
    {T t : ℝ} {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht : t ∈ Ioo (0 : ℝ) T) :
    let uStar := (positiveEquilibrium p ⟨ha, hb⟩).1
    let vStar := (positiveEquilibrium p ⟨ha, hb⟩).2
    let M0 := unitIntervalNormalizedResolverGradientConstant p
    let coefficient :=
      p.a - (p.χ₀ * q) * p.ν * uStar ^ (p.m + p.γ - 1) *
        (2 + p.β * vStar * M0 ^ 2)
    intervalDomainM_rectangleLogGapSlopeBound_with_weight p q uStar u t ≤
      -coefficient *
        ((intervalDomain_clampedUpper uStar u t / uStar) ^ p.α -
          (intervalDomain_clampedLower uStar u t / uStar) ^ p.α) := by
  have _ := hχ
  let uStar := (positiveEquilibrium p ⟨ha, hb⟩).1
  let vStar := (positiveEquilibrium p ⟨ha, hb⟩).2
  let U := intervalDomain_clampedUpper uStar u t
  let L := intervalDomain_clampedLower uStar u t
  let M0 := unitIntervalNormalizedResolverGradientConstant p
  let C := unitIntervalResolverGradientOscillationConstant p
  have huStar : 0 < uStar := positiveEquilibrium_fst_pos p ⟨ha, hb⟩
  have hLpos : 0 < L := intervalDomainM_clampedLower_pos huStar hsol ht
  have hBounds : L ≤ uStar ∧ uStar ≤ U :=
    intervalDomain_clampedLower_le_equilibrium_le_clampedUpper uStar u t
  have hbuα : p.b * uStar ^ p.α = p.a := by
    have hpow : uStar ^ p.α = p.a / p.b := positiveEquilibrium_fst_rpow_alpha p ⟨ha, hb⟩
    rw [hpow, mul_div_cancel₀ _ hb.ne']
  have hM0sq : M0 ^ 2 = p.μ * C ^ 2 := by
    dsimp only [M0, C]
    rw [unitIntervalNormalizedResolverGradientConstant, mul_pow, Real.sq_sqrt p.hμ.le]
  have hvrel : p.μ * vStar = p.ν * uStar ^ p.γ :=
    positiveEquilibrium_elliptic_relation p ⟨ha, hb⟩
  dsimp only
  rw [intervalDomainM_rectangleLogGapSlopeBound_with_weight_eq]
  exact weightedRectangleVectorField_le_strong3 p hm hγ hrel hχweightpos
    huStar hLpos hBounds.1 hBounds.2 hbuα hM0sq hvrel
/-- The rectangle logarithmic gap is nonincreasing on any positive-time tail
where both sensitivity weights are controlled by `q` and the corresponding
effective sensitivity satisfies the third threshold. -/
theorem intervalDomainM_rectangleLogGap_antitone_of_weighted_strong3
    (p : CM2Params) (hm : 1 ≤ p.m)
    (ha : 0 < p.a) (hb : 0 < p.b)
    (hγ : 1 ≤ p.γ)
    (hrel : p.α + 1 ≥ p.m + p.γ +
      (if p.β = 0 then 0 else p.γ))
    (start q : ℝ) (hstart : 0 < start) (hq : 0 ≤ q)
    (hχnonneg : 0 ≤ p.χ₀)
    (hχweightpos : 0 < p.χ₀ * q)
    (hχ : p.χ₀ * q < chiStrong3Formula p
      (unitIntervalNormalizedResolverGradientConstant p)
      (positiveEquilibrium p ⟨ha, hb⟩).1
      (positiveEquilibrium p ⟨ha, hb⟩).2)
    {u v : ℝ → intervalDomainPoint → ℝ}
    (huv : PositiveGlobalBoundedSolution intervalDomainM p u v)
    (hweights : ∀ t, start ≤ t → ∀ y ∈ Icc (0 : ℝ) 1,
      (1 + intervalDomainLift (v t) y) ^ (-p.β) ≤ q ∧
        (1 + intervalDomainLift (v t) y) ^ (-p.β - 1) ≤ q) :
    AntitoneOn
      (intervalDomain_rectangleLogGap
        (positiveEquilibrium p ⟨ha, hb⟩).1 u)
      (Ici start) := by
  let uStar := (positiveEquilibrium p ⟨ha, hb⟩).1
  let vStar := (positiveEquilibrium p ⟨ha, hb⟩).2
  let M0 := unitIntervalNormalizedResolverGradientConstant p
  intro t₁ ht₁ t₂ ht₂ ht
  change start ≤ t₁ at ht₁
  change start ≤ t₂ at ht₂
  let T := t₂ + 1
  have hT : 0 < T := by dsimp [T]; linarith
  have hab : Icc t₁ t₂ ⊆ Ioo (0 : ℝ) T := by
    intro s hs
    rcases hs with ⟨hs₁, hs₂⟩
    exact ⟨lt_of_lt_of_le hstart (ht₁.trans hs₁), by
      dsimp [T]
      exact lt_of_le_of_lt hs₂ (lt_add_one t₂)⟩
  have hsol := huv.classical T hT
  have huStar : 0 < uStar := by
    simpa [uStar] using positiveEquilibrium_fst_pos p ⟨ha, hb⟩
  have hcont := intervalDomainM_rectangleLogGap_continuousOn
    huStar hsol hab
  have hdiniRaw := intervalDomainM_rectangleLogGap_dini_with_weight
    hq
    (fun s hs y hy => (hweights s (ht₁.trans hs.1) y hy).1)
    (fun s hs y hy => (hweights s (ht₁.trans hs.1) y hy).2)
    hχnonneg
    huStar (positiveEquilibrium_logistic_zero p ⟨ha, hb⟩) hsol hab
  have hslope : ∀ x ∈ Ico t₁ t₂,
      intervalDomainM_rectangleLogGapSlopeBound_with_weight
        p q uStar u x ≤ 0 := by
    intro x hx
    have hxpos : x ∈ Ioo (0 : ℝ) T := hab (Ico_subset_Icc_self hx)
    have hs := intervalDomainM_rectangleLogGapSlopeBound_with_weight_le_strong3
      p hm ha hb hγ hrel q hχweightpos hχ hsol hxpos
    let U := intervalDomain_clampedUpper uStar u x
    let L := intervalDomain_clampedLower uStar u x
    have hL : 0 < L := intervalDomainM_clampedLower_pos huStar hsol hxpos
    have hLu : L ≤ uStar :=
      (intervalDomain_clampedLower_le_equilibrium_le_clampedUpper
        uStar u x).1
    have huU : uStar ≤ U :=
      (intervalDomain_clampedLower_le_equilibrium_le_clampedUpper
        uStar u x).2
    have hgap : 0 ≤ (U / uStar) ^ p.α - (L / uStar) ^ p.α := by
      exact sub_nonneg.mpr (Real.rpow_le_rpow
        (div_pos hL huStar).le
        (div_le_div_of_nonneg_right (hLu.trans huU) huStar.le)
        p.hα.le)
    have hc : 0 < p.a - (p.χ₀ * q) * p.ν * uStar ^ (p.m + p.γ - 1) *
        (2 + p.β * vStar * M0 ^ 2) := by
      simpa [uStar, vStar, M0] using
        intervalDomainM_strong3_decayCoefficient_pos_of_chi
          p hm ha hb (p.χ₀ * q) hχ
    have hnonpos : -(p.a - (p.χ₀ * q) * p.ν * uStar ^ (p.m + p.γ - 1) *
        (2 + p.β * vStar * M0 ^ 2)) *
          ((U / uStar) ^ p.α - (L / uStar) ^ p.α) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) hgap
    have hs' : intervalDomainM_rectangleLogGapSlopeBound_with_weight
          p q uStar u x ≤
        -(p.a - (p.χ₀ * q) * p.ν * uStar ^ (p.m + p.γ - 1) *
          (2 + p.β * vStar * M0 ^ 2)) *
            ((U / uStar) ^ p.α - (L / uStar) ^ p.α) := by
      simpa [uStar, vStar, M0, U, L] using hs
    exact hs'.trans hnonpos
  have hdini : ∀ x ∈ Ico t₁ t₂, ∀ r : ℝ, 0 < r →
      ∃ᶠ z in nhdsWithin x (Ioi x),
        (z - x)⁻¹ *
          (intervalDomain_rectangleLogGap uStar u z -
            intervalDomain_rectangleLogGap uStar u x) < r := by
    intro x hx r hr
    exact hdiniRaw x hx r ((hslope x hx).trans_lt hr)
  exact Chemotaxis.Paper2.Lemma31Closure.mono_of_dini_window hcont hdini
    (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht) ht
end
end Chemotaxis.Paper3
end

open Chemotaxis.Paper2 hiding BoundedDomainData Lemma_3_1
open Filter Set Topology
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2 hiding BoundedDomainData Lemma_3_1
open Chemotaxis
open Chemotaxis.Paper3

theorem solution
    (p : CM2Params) (hm : 1 ≤ p.m)
    (ha : 0 < p.a) (hb : 0 < p.b)
    (hγ : 1 ≤ p.γ)
    (hrel : p.α + 1 ≥ p.m + p.γ +
      (if p.β = 0 then 0 else p.γ))
    (start weight : ℝ) (hstart : 0 < start) (hweight_nonneg : 0 ≤ weight)
    (hχnonneg : 0 ≤ p.χ₀)
    (hχweightpos : 0 < p.χ₀ * weight)
    (hχ : p.χ₀ * weight < chiStrong3Formula p
      (unitIntervalNormalizedResolverGradientConstant p)
      (positiveEquilibrium p ⟨ha, hb⟩).1
      (positiveEquilibrium p ⟨ha, hb⟩).2)
    {u v : ℝ → intervalDomainPoint → ℝ}
    (huv : PositiveGlobalBoundedSolution intervalDomainM p u v)
    (hweights : ∀ t, start ≤ t → ∀ y ∈ Icc (0 : ℝ) 1,
      (1 + intervalDomainLift (v t) y) ^ (-p.β) ≤ weight ∧
        (1 + intervalDomainLift (v t) y) ^ (-p.β - 1) ≤ weight) :
    Tendsto
      (intervalDomain_rectangleLogGap
        (positiveEquilibrium p ⟨ha, hb⟩).1 u)
      atTop (nhds 0) := by
  let uStar := (positiveEquilibrium p ⟨ha, hb⟩).1
  let vStar := (positiveEquilibrium p ⟨ha, hb⟩).2
  let M0 := unitIntervalNormalizedResolverGradientConstant p
  let G := intervalDomain_rectangleLogGap uStar u
  let c := p.a - (p.χ₀ * weight) * p.ν * uStar ^ (p.m + p.γ - 1) *
    (2 + p.β * vStar * M0 ^ 2)
  have huStar : 0 < uStar := by
    simpa [uStar] using positiveEquilibrium_fst_pos p ⟨ha, hb⟩
  have hc : 0 < c := by
    simpa [c, uStar, vStar, M0] using
      intervalDomainM_strong3_decayCoefficient_pos_of_chi
        p hm ha hb (p.χ₀ * weight) hχ
  have hnonneg : ∀ t : ℝ, start ≤ t → 0 ≤ G t := by
    intro t ht
    let T := t + 1
    have hT : 0 < T := by dsimp [T]; linarith
    have htT : t ∈ Ioo (0 : ℝ) T := by
      exact ⟨lt_of_lt_of_le hstart ht, by
        dsimp [T]
        exact lt_add_one t⟩
    exact intervalDomainM_rectangleLogGap_nonneg huStar
      (huv.classical T hT) htT
  have hmono : AntitoneOn G (Ici start) := by
    simpa [G, uStar] using
      intervalDomainM_rectangleLogGap_antitone_of_weighted_strong3
        p hm ha hb hγ hrel start weight hstart hweight_nonneg hχnonneg
          hχweightpos hχ huv hweights
  rw [Metric.tendsto_atTop]
  intro epsilon hepsilon
  have hexists : ∃ tau : ℝ, start ≤ tau ∧ G tau < epsilon := by
    by_contra hnone
    push Not at hnone
    let decay : ℝ := c * (1 - Real.exp (-p.α * epsilon))
    have hexp : Real.exp (-p.α * epsilon) < 1 := by
      rw [Real.exp_lt_one_iff]
      nlinarith [mul_pos p.hα hepsilon]
    have hdecayPos : 0 < decay := by
      exact mul_pos hc (sub_pos.mpr hexp)
    let B : ℝ := start + (G start + 1) / decay
    have hGstart : 0 ≤ G start := hnonneg start le_rfl
    have hB : start ≤ B := by
      dsimp [B]
      exact le_add_of_nonneg_right
        (div_nonneg (by linarith) hdecayPos.le)
    let T := B + 1
    have hT : 0 < T := by dsimp [T]; linarith
    have hab : Icc start B ⊆ Ioo (0 : ℝ) T := by
      intro s hs
      rcases hs with ⟨hs₁, hs₂⟩
      exact ⟨lt_of_lt_of_le hstart hs₁, by
        dsimp [T]
        exact lt_of_le_of_lt hs₂ (lt_add_one B)⟩
    have hsol := huv.classical T hT
    have hcont : ContinuousOn G (Icc start B) := by
      simpa [G] using intervalDomainM_rectangleLogGap_continuousOn
        huStar hsol hab
    have hdini : ∀ x ∈ Ico start B, ∀ r : ℝ,
        intervalDomainM_rectangleLogGapSlopeBound_with_weight
            p weight uStar u x < r →
          ∃ᶠ z in nhdsWithin x (Ioi x),
            (z - x)⁻¹ * (G z - G x) < r := by
      simpa [G] using intervalDomainM_rectangleLogGap_dini_with_weight
        hweight_nonneg
        (fun s hs y hy => (hweights s (hs.1) y hy).1)
        (fun s hs y hy => (hweights s (hs.1) y hy).2)
        hχnonneg huStar
          (positiveEquilibrium_logistic_zero p ⟨ha, hb⟩) hsol hab
    have hslope : ∀ x ∈ Ico start B,
        intervalDomainM_rectangleLogGapSlopeBound_with_weight
          p weight uStar u x ≤ -decay := by
      intro x hx
      have hxpos : x ∈ Ioo (0 : ℝ) T := hab (Ico_subset_Icc_self hx)
      have hs := intervalDomainM_rectangleLogGapSlopeBound_with_weight_le_strong3
        p hm ha hb hγ hrel weight hχweightpos hχ hsol hxpos
      let U := intervalDomain_clampedUpper uStar u x
      let L := intervalDomain_clampedLower uStar u x
      let X := U / uStar
      let Y := L / uStar
      let Gα := X ^ p.α - Y ^ p.α
      have hL : 0 < L := intervalDomainM_clampedLower_pos huStar hsol hxpos
      have hLu : L ≤ uStar :=
        (intervalDomain_clampedLower_le_equilibrium_le_clampedUpper
          uStar u x).1
      have huU : uStar ≤ U :=
        (intervalDomain_clampedLower_le_equilibrium_le_clampedUpper
          uStar u x).2
      have hX : 1 ≤ X := (one_le_div huStar).2 huU
      have hY : 0 < Y := div_pos hL huStar
      have hY1 : Y ≤ 1 := (div_le_one huStar).2 hLu
      have hUpos : 0 < U := huStar.trans_le huU
      have hlogNorm : G x = Real.log X - Real.log Y := by
        dsimp [G, intervalDomain_rectangleLogGap, X, Y, U, L]
        rw [Real.log_div hUpos.ne' huStar.ne',
          Real.log_div hL.ne' huStar.ne']
        ring
      have hgapLower : 1 - Real.exp (-p.α * epsilon) ≤ Gα := by
        exact one_sub_exp_neg_mul_le_rpow_gap_of_straddles_one
          hY hY1 hX p.hα (by rw [← hlogNorm]; exact hnone x hx.1)
      have hs' : intervalDomainM_rectangleLogGapSlopeBound_with_weight
          p weight uStar u x ≤
          -c * Gα := by
        simpa [uStar, vStar, M0, c, U, L, X, Y, Gα] using hs
      calc
        intervalDomainM_rectangleLogGapSlopeBound_with_weight
            p weight uStar u x ≤
            -c * Gα := hs'
        _ ≤ -c * (1 - Real.exp (-p.α * epsilon)) :=
          mul_le_mul_of_nonpos_left hgapLower (neg_nonpos.mpr hc.le)
        _ = -decay := by dsimp [decay]; ring
    have hlinearDecay := le_sub_mul_of_dini_upper_bound
      hcont hdini hslope (t₁ := start) (t₂ := B)
      (Set.left_mem_Icc.mpr hB) (Set.right_mem_Icc.mpr hB) hB
    have hneg : G B ≤ -1 := by
      calc
        G B ≤ G start - decay * (B - start) := hlinearDecay
        _ = -1 := by
          dsimp [B]
          field_simp [hdecayPos.ne']
          ring
    have hGB := hnonneg B hB
    linarith
  obtain ⟨tau, htau, hclose⟩ := hexists
  refine ⟨tau, ?_⟩
  intro t httau
  have ht : start ≤ t := htau.trans httau
  have hGt : G t ≤ G tau :=
    hmono htau ht httau
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hnonneg t ht)]
  exact hGt.trans_lt hclose
