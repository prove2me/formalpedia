-- Prove2me | solution 1 for Chemotaxis.SlowChemotaxis.exists_datum_with_bounded_lifespan
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:38:33.75389+00:00
-- url     : https://prove2.me/submissions/137fbaff-d33c-4458-9f82-afad304848bc

import Definitions.hex_a8.hex_53.Def_Chemotaxis_PDE_Interval_IntervalDomainContinuousExtension
import Definitions.hex_6a.hex_06.Def_Chemotaxis_PDE_Interval_IntervalUnderIntegralLeibniz
import Definitions.hex_cd.hex_99.Def_Chemotaxis_Paper2_IntervalDomainLpTimeLeibniz
import Definitions.hex_57.hex_db.Def_Chemotaxis_Paper2_IntervalDomainMLpEnergy
import Definitions.hex_a3.hex_bf.Def_Chemotaxis_Paper2_IntervalDomainMMass
import Definitions.hex_a3.hex_eb.Def_Chemotaxis_SlowChemotaxis_Contact
import Definitions.hex_e4.hex_d1.Def_Chemotaxis_SlowChemotaxis_FiniteTimeVanishing
import Definitions.hex_23.hex_ca.Def_Chemotaxis_SlowChemotaxis_FluxBounds
import Definitions.hex_c1.hex_e2.Def_Chemotaxis_SlowChemotaxis_SmallNearZero
import Mathlib
import Theorems.hex_f1.hex_82.Thm_Chemotaxis_MinPersistenceAtoms_elliptic_sup_bound
import Theorems.hex_a8.hex_eb.Thm_Chemotaxis_SlowChemotaxis_signal_lower_of_mass_upper

set_option maxSynthPendingDepth 3

section
open Set Filter Topology
noncomputable section
namespace Chemotaxis.MinPersistenceAtoms
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- **Boundary (left) second-derivative test.**  A right-boundary minimum with
vanishing Neumann right-limit forces a nonnegative `w''` right-limit. -/
theorem boundary_min_deriv2_rlimit_nonneg
    {w : ℝ → ℝ} {η V : ℝ} (hη : 0 < η)
    (hwcont : ContinuousWithinAt w (Set.Ici 0) 0)
    (hmin : ∀ x ∈ Set.Ioo (0 : ℝ) η, w 0 ≤ w x)
    (hd1 : ∀ x ∈ Set.Ioo (0 : ℝ) η, HasDerivAt w (deriv w x) x)
    (hd2 : ∀ x ∈ Set.Ioo (0 : ℝ) η, HasDerivAt (deriv w) (deriv (deriv w) x) x)
    (hw'lim : Tendsto (deriv w) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (hw''lim : Tendsto (deriv (deriv w)) (nhdsWithin 0 (Set.Ioi 0)) (nhds V)) :
    0 ≤ V := by
  by_contra hV
  push Not at hV
  -- A right-neighbourhood `(0,δ)` where `w'' < V/2 < 0`.
  have hVhalf : V / 2 < 0 := by linarith
  have hev : ∀ᶠ x in nhdsWithin 0 (Set.Ioi 0), deriv (deriv w) x < V / 2 :=
    hw''lim.eventually_lt_const (by linarith)
  obtain ⟨δ, hδ_mem, hδ_sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (Filter.inter_mem hev (Ioo_mem_nhdsGT hη))
  have hδ_pos : 0 < δ := hδ_mem
  have hw''neg : ∀ x ∈ Set.Ioo (0:ℝ) δ, deriv (deriv w) x < 0 := fun x hx =>
    lt_trans (hδ_sub hx).1 hVhalf
  have hsubη : Set.Ioo (0:ℝ) δ ⊆ Set.Ioo (0:ℝ) η := fun x hx => (hδ_sub hx).2
  -- `w'` is antitone on `(0,δ)` (`w'' ≤ 0`).
  have hw'_anti : AntitoneOn (deriv w) (Set.Ioo (0:ℝ) δ) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioo _ _) ?_ ?_ ?_
    · exact fun x hx => ((hd2 x (hsubη hx)).continuousAt).continuousWithinAt
    · intro x hx
      rw [interior_Ioo] at hx
      exact (hd2 x (hsubη hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ioo] at hx
      rw [(hd2 x (hsubη hx)).deriv]
      exact (hw''neg x hx).le
  -- Hence `w' ≤ 0` on `(0,δ)` (antitone with right-limit `0`).
  have hw'_nonpos : ∀ x ∈ Set.Ioo (0:ℝ) δ, deriv w x ≤ 0 := by
    intro x hx
    refine ge_of_tendsto hw'lim ?_
    filter_upwards [Ioo_mem_nhdsGT hx.1] with y hy
    exact hw'_anti ⟨hy.1, lt_trans hy.2 hx.2⟩ hx (le_of_lt hy.2)
  -- Hence `w` is antitone on `(0,δ)`.
  have hw_anti : AntitoneOn w (Set.Ioo (0:ℝ) δ) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioo _ _) ?_ ?_ ?_
    · exact fun x hx => ((hd1 x (hsubη hx)).continuousAt).continuousWithinAt
    · intro x hx
      rw [interior_Ioo] at hx
      exact (hd1 x (hsubη hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ioo] at hx
      exact hw'_nonpos x hx
  -- `w(x) ≤ w(0)` (antitone with right-limit `w(0)`); with `hmin`, `w(x)=w(0)`.
  have hw_le : ∀ x ∈ Set.Ioo (0:ℝ) δ, w x ≤ w 0 := by
    intro x hx
    have hcont0 : Tendsto w (nhdsWithin 0 (Set.Ioi 0)) (nhds (w 0)) :=
      hwcont.mono_left (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)
    refine ge_of_tendsto hcont0 ?_
    filter_upwards [Ioo_mem_nhdsGT hx.1] with y hy
    exact hw_anti ⟨hy.1, lt_trans hy.2 hx.2⟩ hx (le_of_lt hy.2)
  have hw_const : ∀ x ∈ Set.Ioo (0:ℝ) δ, w x = w 0 := fun x hx =>
    le_antisymm (hw_le x hx) (hmin x (hsubη hx))
  -- `w ≡ w 0` on the open `(0,δ)` ⇒ `w'' = 0` there ⇒ contradiction.
  set x₀ : ℝ := δ / 2 with hx₀_def
  have hx₀_mem : x₀ ∈ Set.Ioo (0:ℝ) δ := ⟨by positivity, by simp only [hx₀_def]; linarith⟩
  have hev_const : w =ᶠ[nhds x₀] (fun _ => w 0) :=
    Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx₀_mem)
      (fun y hy => hw_const y hy)
  have hderiv0 : deriv w =ᶠ[nhds x₀] (fun _ => (0:ℝ)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx₀_mem] with y hy
    have : w =ᶠ[nhds y] (fun _ => w 0) :=
      Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hy)
        (fun z hz => hw_const z hz)
    rw [this.deriv_eq]; exact deriv_const y (w 0)
  have hd2_zero : deriv (deriv w) x₀ = 0 := by
    rw [hderiv0.deriv_eq]; exact deriv_const x₀ 0
  exact absurd hd2_zero (ne_of_lt (hw''neg x₀ hx₀_mem))
end Chemotaxis.MinPersistenceAtoms
end
end

section
open Set Filter Topology
noncomputable section
namespace Chemotaxis.MinPersistenceAtoms
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- **Boundary (right) second-derivative test.** -/
theorem boundary_min_deriv2_llimit_nonneg
    {w : ℝ → ℝ} {η V : ℝ} (hη : 0 < η)
    (hwcont : ContinuousWithinAt w (Set.Iic 1) 1)
    (hmin : ∀ x ∈ Set.Ioo (1 - η) 1, w 1 ≤ w x)
    (hd1 : ∀ x ∈ Set.Ioo (1 - η) 1, HasDerivAt w (deriv w x) x)
    (hd2 : ∀ x ∈ Set.Ioo (1 - η) 1, HasDerivAt (deriv w) (deriv (deriv w) x) x)
    (hw'lim : Tendsto (deriv w) (nhdsWithin 1 (Set.Iio 1)) (nhds 0))
    (hw''lim : Tendsto (deriv (deriv w)) (nhdsWithin 1 (Set.Iio 1)) (nhds V)) :
    0 ≤ V := by
  by_contra hV
  push Not at hV
  have hVhalf : V / 2 < 0 := by linarith
  have hev : ∀ᶠ x in nhdsWithin 1 (Set.Iio 1), deriv (deriv w) x < V / 2 :=
    hw''lim.eventually_lt_const (by linarith)
  obtain ⟨δ, hδ_mem, hδ_sub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp
    (Filter.inter_mem hev (Ioo_mem_nhdsLT (by linarith : 1 - η < 1)))
  have hδ_lt : δ < 1 := hδ_mem
  have hw''neg : ∀ x ∈ Set.Ioo δ 1, deriv (deriv w) x < 0 := fun x hx =>
    lt_trans (hδ_sub hx).1 hVhalf
  have hsubη : Set.Ioo δ 1 ⊆ Set.Ioo (1 - η) 1 := fun x hx => (hδ_sub hx).2
  -- `w'` antitone on `(δ,1)`.
  have hw'_anti : AntitoneOn (deriv w) (Set.Ioo δ 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioo _ _) ?_ ?_ ?_
    · exact fun x hx => ((hd2 x (hsubη hx)).continuousAt).continuousWithinAt
    · intro x hx; rw [interior_Ioo] at hx
      exact (hd2 x (hsubη hx)).differentiableAt.differentiableWithinAt
    · intro x hx; rw [interior_Ioo] at hx
      rw [(hd2 x (hsubη hx)).deriv]; exact (hw''neg x hx).le
  -- `w' ≥ 0` on `(δ,1)` (antitone with left-limit `0` at the right end).
  have hw'_nonneg : ∀ x ∈ Set.Ioo δ 1, 0 ≤ deriv w x := by
    intro x hx
    refine le_of_tendsto hw'lim ?_
    filter_upwards [Ioo_mem_nhdsLT hx.2] with y hy
    exact hw'_anti hx ⟨lt_trans hx.1 hy.1, hy.2⟩ (le_of_lt hy.1)
  -- `w` monotone on `(δ,1)`.
  have hw_mono : MonotoneOn w (Set.Ioo δ 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioo _ _) ?_ ?_ ?_
    · exact fun x hx => ((hd1 x (hsubη hx)).continuousAt).continuousWithinAt
    · intro x hx; rw [interior_Ioo] at hx
      exact (hd1 x (hsubη hx)).differentiableAt.differentiableWithinAt
    · intro x hx; rw [interior_Ioo] at hx; exact hw'_nonneg x hx
  -- `w(x) ≤ w(1)` (monotone with left-limit `w(1)`); with `hmin`, `w(x)=w(1)`.
  have hw_le : ∀ x ∈ Set.Ioo δ 1, w x ≤ w 1 := by
    intro x hx
    have hcont1 : Tendsto w (nhdsWithin 1 (Set.Iio 1)) (nhds (w 1)) :=
      hwcont.mono_left (nhdsWithin_mono 1 Set.Iio_subset_Iic_self)
    refine ge_of_tendsto hcont1 ?_
    filter_upwards [Ioo_mem_nhdsLT hx.2] with y hy
    exact hw_mono hx ⟨lt_trans hx.1 hy.1, hy.2⟩ (le_of_lt hy.1)
  have hw_const : ∀ x ∈ Set.Ioo δ 1, w x = w 1 := fun x hx =>
    le_antisymm (hw_le x hx) (hmin x (hsubη hx))
  -- `w ≡ w 1` on the open `(δ,1)` ⇒ `w'' = 0` there ⇒ contradiction.
  set x₀ : ℝ := (δ + 1) / 2 with hx₀_def
  have hx₀_mem : x₀ ∈ Set.Ioo δ 1 := ⟨by simp only [hx₀_def]; linarith,
    by simp only [hx₀_def]; linarith⟩
  have hderiv0 : deriv w =ᶠ[nhds x₀] (fun _ => (0:ℝ)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx₀_mem] with y hy
    have : w =ᶠ[nhds y] (fun _ => w 1) :=
      Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hy)
        (fun z hz => hw_const z hz)
    rw [this.deriv_eq]; exact deriv_const y (w 1)
  have hd2_zero : deriv (deriv w) x₀ = 0 := by
    rw [hderiv0.deriv_eq]; exact deriv_const x₀ 0
  exact absurd hd2_zero (ne_of_lt (hw''neg x₀ hx₀_mem))
end Chemotaxis.MinPersistenceAtoms
end
end

section
noncomputable section
namespace Chemotaxis.MinPersistenceAtoms
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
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
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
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
end Chemotaxis.MinPersistenceAtoms
end
end

section
open Set Filter Topology
namespace Chemotaxis.SlowChemotaxis
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- Let `F` be continuous on `(0,T) × [0,d]`, positive for times below `δ`, and nonpositive
at some point with time `t₁`.  Then there are a time `t ≤ t₁` and a point `x` with
`F t x = 0`, and `F` is nonnegative at all times up to and including `t`. -/
theorem exists_first_contact {F : ℝ → ℝ → ℝ} {T d δ t₁ x₁ : ℝ}
    (hF : ContinuousOn (Function.uncurry F) (Ioo 0 T ×ˢ Icc 0 d))
    (hδ : 0 < δ)
    (hpos : ∀ t, 0 < t → t < δ → t < T → ∀ x ∈ Icc 0 d, 0 < F t x)
    (ht₁ : t₁ ∈ Ioo 0 T) (hx₁ : x₁ ∈ Icc 0 d) (hneg : F t₁ x₁ ≤ 0) :
    ∃ t ∈ Ioc 0 t₁, ∃ x ∈ Icc 0 d, F t x = 0 ∧
      ∀ s ∈ Ioc 0 t, ∀ y ∈ Icc 0 d, 0 ≤ F s y := by
  have hδt₁ : δ ≤ t₁ := by
    by_contra h
    exact absurd (hpos t₁ ht₁.1 (not_le.mp h) ht₁.2 x₁ hx₁) (not_lt.mpr hneg)
  set S : Set (ℝ × ℝ) := Icc (δ / 2) t₁ ×ˢ Icc 0 d with hS
  have hScompact : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hSsub : S ⊆ Ioo 0 T ×ˢ Icc 0 d := by
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    exact ⟨⟨(half_pos hδ).trans_le ht.1, ht.2.trans_lt ht₁.2⟩, hx⟩
  have hKclosed : IsClosed (S ∩ Function.uncurry F ⁻¹' Iic 0) :=
    (hF.mono hSsub).preimage_isClosed_of_isClosed hScompact.isClosed isClosed_Iic
  have hKcompact : IsCompact (S ∩ Function.uncurry F ⁻¹' Iic 0) :=
    hScompact.of_isClosed_subset hKclosed inter_subset_left
  have hKne : (S ∩ Function.uncurry F ⁻¹' Iic 0).Nonempty :=
    ⟨(t₁, x₁), ⟨⟨(half_le_self hδ.le).trans hδt₁, le_rfl⟩, hx₁⟩, hneg⟩
  obtain ⟨⟨t, x⟩, ⟨⟨ht, hx⟩, hFle⟩, hmin⟩ :=
    hKcompact.exists_isMinOn hKne continuous_fst.continuousOn
  have hFle' : F t x ≤ 0 := hFle
  have ht0 : 0 < t := (half_pos hδ).trans_le ht.1
  have htT : t < T := ht.2.trans_lt ht₁.2
  have hδt : δ ≤ t := by
    by_contra h
    exact absurd (hpos t ht0 (not_le.mp h) htT x hx) (not_lt.mpr hFle')
  have hbefore : ∀ s, 0 < s → s < t → ∀ y ∈ Icc 0 d, 0 < F s y := by
    intro s hs0 hst y hy
    by_contra h
    rcases lt_or_ge s δ with hsδ | hsδ
    · exact h (hpos s hs0 hsδ (hst.trans htT) y hy)
    · have hmem : (s, y) ∈ S ∩ Function.uncurry F ⁻¹' Iic 0 :=
        ⟨⟨⟨(half_le_self hδ.le).trans hsδ, hst.le.trans ht.2⟩, hy⟩, not_lt.mp h⟩
      have : t ≤ s := hmin hmem
      exact absurd hst (not_lt.mpr this)
  have hat : ∀ y ∈ Icc 0 d, 0 ≤ F t y := by
    intro y hy
    have hcont : ContinuousOn (fun s : ℝ => F s y) (Ioo 0 T) :=
      hF.comp (by fun_prop : Continuous fun s : ℝ => (s, y)).continuousOn
        (fun s hs => ⟨hs, hy⟩)
    have hlim : Tendsto (fun s : ℝ => F s y) (𝓝[<] t) (𝓝 (F t y)) :=
      ((hcont.continuousAt (Ioo_mem_nhds ht0 htT)).tendsto).mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsLT ht0] with s hs
    exact (hbefore s hs.1 hs.2 y hy).le
  refine ⟨t, ⟨ht0, ht.2⟩, x, hx, le_antisymm hFle' (hat x hx), ?_⟩
  intro s hs y hy
  rcases hs.2.lt_or_eq with hst | rfl
  · exact (hbefore s hs.1 hst y hy).le
  · exact hat y hy
end Chemotaxis.SlowChemotaxis
end

section
namespace Chemotaxis.SlowChemotaxis
variable {m β μ ν γ U Ux V Vx : ℝ}
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- An upper bound for minus the chemotaxis term when `0 < u ≤ M`, `|v_x| ≤ S`, `u_x ≥ 0`
and `u^(m-1) u_x ≤ D`.  It does not use the sign of `v_x`. -/
theorem neg_fluxDivergence_le {M S D : ℝ}
    (hm : 0 < m) (hβ : 0 ≤ β) (hμ : 0 ≤ μ) (hν : 0 ≤ ν) (hγ : 0 ≤ γ)
    (hU : 0 < U) (hUM : U ≤ M) (hV : 0 ≤ V) (hVx : |Vx| ≤ S)
    (hUx : 0 ≤ Ux) (hD : U ^ (m - 1) * Ux ≤ D) :
    -fluxDivergence m β μ ν γ U Ux V Vx ≤
      m * D * S + M ^ m * (ν * M ^ γ) + β * M ^ m * S ^ 2 := by
  have hbase : 1 ≤ 1 + V := by linarith
  have hf0 : 0 ≤ (1 + V) ^ (-β) := Real.rpow_nonneg (by linarith) _
  have hf1 : (1 + V) ^ (-β) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hbase (by linarith)
  have hg0 : 0 ≤ (1 + V) ^ (-β - 1) := Real.rpow_nonneg (by linarith) _
  have hg1 : (1 + V) ^ (-β - 1) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hbase (by linarith)
  have hS : 0 ≤ S := (abs_nonneg _).trans hVx
  have hM : 0 ≤ M := hU.le.trans hUM
  have hUm : U ^ m ≤ M ^ m := Real.rpow_le_rpow hU.le hUM hm.le
  have hUm0 : 0 ≤ U ^ m := Real.rpow_nonneg hU.le _
  have hUγ : U ^ γ ≤ M ^ γ := Real.rpow_le_rpow hU.le hUM hγ
  have hUγ0 : 0 ≤ U ^ γ := Real.rpow_nonneg hU.le _
  have hG0 : 0 ≤ U ^ (m - 1) * Ux := mul_nonneg (Real.rpow_nonneg hU.le _) hUx
  have h1 : -((m * U ^ (m - 1) * Ux) * Vx * (1 + V) ^ (-β)) ≤ m * D * S := by
    calc -((m * U ^ (m - 1) * Ux) * Vx * (1 + V) ^ (-β))
        = (m * (U ^ (m - 1) * Ux)) * ((-Vx) * (1 + V) ^ (-β)) := by ring
      _ ≤ (m * (U ^ (m - 1) * Ux)) * S := by
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hm.le hG0)
          calc (-Vx) * (1 + V) ^ (-β) ≤ S * (1 + V) ^ (-β) :=
                mul_le_mul_of_nonneg_right ((neg_le_abs Vx).trans hVx) hf0
            _ ≤ S * 1 := mul_le_mul_of_nonneg_left hf1 hS
            _ = S := mul_one S
      _ ≤ m * D * S :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hD hm.le) hS
  have h2 : -(U ^ m * (μ * V - ν * U ^ γ) * (1 + V) ^ (-β)) ≤
      M ^ m * (ν * M ^ γ) := by
    calc -(U ^ m * (μ * V - ν * U ^ γ) * (1 + V) ^ (-β))
        = U ^ m * (1 + V) ^ (-β) * (ν * U ^ γ) -
            U ^ m * (1 + V) ^ (-β) * (μ * V) := by ring
      _ ≤ U ^ m * (1 + V) ^ (-β) * (ν * U ^ γ) :=
          sub_le_self _ (mul_nonneg (mul_nonneg hUm0 hf0) (mul_nonneg hμ hV))
      _ ≤ M ^ m * (ν * M ^ γ) := by
          refine mul_le_mul ?_ (mul_le_mul_of_nonneg_left hUγ hν)
            (mul_nonneg hν hUγ0) (Real.rpow_nonneg hM _)
          calc U ^ m * (1 + V) ^ (-β) ≤ U ^ m * 1 :=
                mul_le_mul_of_nonneg_left hf1 hUm0
            _ ≤ M ^ m := by rw [mul_one]; exact hUm
  have hVx2 : Vx ^ 2 ≤ S ^ 2 := sq_le_sq' (abs_le.mp hVx).1 (abs_le.mp hVx).2
  have h3 : β * U ^ m * Vx ^ 2 * (1 + V) ^ (-β - 1) ≤ β * M ^ m * S ^ 2 := by
    calc β * U ^ m * Vx ^ 2 * (1 + V) ^ (-β - 1)
        ≤ β * U ^ m * Vx ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left hg1
            (mul_nonneg (mul_nonneg hβ hUm0) (sq_nonneg _))
      _ = β * U ^ m * Vx ^ 2 := mul_one _
      _ ≤ β * M ^ m * S ^ 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hUm hβ) hVx2 (sq_nonneg _)
            (mul_nonneg hβ (Real.rpow_nonneg hM _))
  unfold fluxDivergence
  linarith
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- If `u_x, v_x ≥ 0`, `v ≤ V₁`, `2κ ≤ μ v - ν u^γ` and `β v_x² ≤ κ`, then the chemotaxis
term is at least `(1 + V₁)^(-β) κ u^m`. -/
theorem le_fluxDivergence {V₁ κ : ℝ}
    (hm : 0 < m) (hβ : 0 ≤ β) (hκ : 0 ≤ κ)
    (hU : 0 < U) (hV : 0 ≤ V) (hV₁ : V ≤ V₁) (hUx : 0 ≤ Ux) (hVx : 0 ≤ Vx)
    (hsource : 2 * κ ≤ μ * V - ν * U ^ γ) (hgrad : β * Vx ^ 2 ≤ κ) :
    U ^ m * ((1 + V₁) ^ (-β) * κ) ≤ fluxDivergence m β μ ν γ U Ux V Vx := by
  have hbase : 1 ≤ 1 + V := by linarith
  have hf0 : 0 ≤ (1 + V) ^ (-β) := Real.rpow_nonneg (by linarith) _
  have hfV : (1 + V₁) ^ (-β) ≤ (1 + V) ^ (-β) :=
    Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)
  have hgf : (1 + V) ^ (-β - 1) ≤ (1 + V) ^ (-β) :=
    Real.rpow_le_rpow_of_exponent_le hbase (by linarith)
  have hUm0 : 0 ≤ U ^ m := Real.rpow_nonneg hU.le _
  have h1 : 0 ≤ (m * U ^ (m - 1) * Ux) * Vx * (1 + V) ^ (-β) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hm.le
      (Real.rpow_nonneg hU.le _)) hUx) hVx) hf0
  have hb : 0 ≤ β * Vx ^ 2 := mul_nonneg hβ (sq_nonneg _)
  have h2 : (1 + V₁) ^ (-β) * κ ≤
      (μ * V - ν * U ^ γ) * (1 + V) ^ (-β) - β * Vx ^ 2 * (1 + V) ^ (-β - 1) := by
    calc (1 + V₁) ^ (-β) * κ ≤ (1 + V) ^ (-β) * κ :=
          mul_le_mul_of_nonneg_right hfV hκ
      _ = 2 * κ * (1 + V) ^ (-β) - κ * (1 + V) ^ (-β) := by ring
      _ ≤ (μ * V - ν * U ^ γ) * (1 + V) ^ (-β) -
            β * Vx ^ 2 * (1 + V) ^ (-β - 1) := by
          refine sub_le_sub (mul_le_mul_of_nonneg_right hsource hf0) ?_
          exact (mul_le_mul_of_nonneg_left hgf hb).trans
            (mul_le_mul_of_nonneg_right hgrad hf0)
  have h3 := mul_le_mul_of_nonneg_left h2 hUm0
  unfold fluxDivergence
  linarith
end Chemotaxis.SlowChemotaxis
end

section
open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain Chemotaxis.Paper2
open Chemotaxis.MinPersistenceAtoms
open Set Filter Topology
noncomputable section
namespace Chemotaxis.Paper2.Lemma31Closure
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- **Boundary (left) maximum 2nd-derivative test.**  Dual of
`boundary_min_deriv2_rlimit_nonneg` via `w ↦ −w`: a left-boundary maximum with
vanishing Neumann right-limit forces a nonpositive `w''` right-limit. -/
theorem boundary_max_deriv2_rlimit_nonpos
    {w : ℝ → ℝ} {η V : ℝ} (hη : 0 < η)
    (hwcont : ContinuousWithinAt w (Set.Ici 0) 0)
    (hmax : ∀ x ∈ Set.Ioo (0 : ℝ) η, w x ≤ w 0)
    (hd1 : ∀ x ∈ Set.Ioo (0 : ℝ) η, HasDerivAt w (deriv w x) x)
    (hd2 : ∀ x ∈ Set.Ioo (0 : ℝ) η, HasDerivAt (deriv w) (deriv (deriv w) x) x)
    (hw'lim : Tendsto (deriv w) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (hw''lim : Tendsto (deriv (deriv w)) (nhdsWithin 0 (Set.Ioi 0)) (nhds V)) :
    V ≤ 0 := by
  -- `deriv (fun y => -w y) = -deriv w` (function-level neg, matching `HasDerivAt.neg`).
  have hd1neg : deriv (fun y => -w y) = -deriv w := by
    funext y; exact deriv.neg
  have hd2neg : deriv (deriv (fun y => -w y)) = -deriv (deriv w) := by
    rw [hd1neg]; funext y; exact deriv.neg
  have key : 0 ≤ -V := by
    refine boundary_min_deriv2_rlimit_nonneg (w := fun y => -w y) (η := η) (V := -V)
      hη hwcont.neg (fun x hx => neg_le_neg (hmax x hx)) ?_ ?_ ?_ ?_
    · intro x hx
      rw [hd1neg]; exact (hd1 x hx).neg
    · intro x hx
      rw [hd1neg, ((hd2 x hx).neg).deriv]; exact (hd2 x hx).neg
    · rw [hd1neg]
      have hsimpa := hw'lim.neg
      first
        | exact hsimpa
        | (have hsimpa := hsimpa; simp only [neg_zero] at hsimpa ⊢; exact hsimpa)
    · rw [hd2neg]
      exact hw''lim.neg
  linarith
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- **Boundary (right) maximum 2nd-derivative test.**  Dual of
`boundary_min_deriv2_llimit_nonneg` via `w ↦ −w`. -/
theorem boundary_max_deriv2_llimit_nonpos
    {w : ℝ → ℝ} {η V : ℝ} (hη : 0 < η)
    (hwcont : ContinuousWithinAt w (Set.Iic 1) 1)
    (hmax : ∀ x ∈ Set.Ioo (1 - η) 1, w x ≤ w 1)
    (hd1 : ∀ x ∈ Set.Ioo (1 - η) 1, HasDerivAt w (deriv w x) x)
    (hd2 : ∀ x ∈ Set.Ioo (1 - η) 1, HasDerivAt (deriv w) (deriv (deriv w) x) x)
    (hw'lim : Tendsto (deriv w) (nhdsWithin 1 (Set.Iio 1)) (nhds 0))
    (hw''lim : Tendsto (deriv (deriv w)) (nhdsWithin 1 (Set.Iio 1)) (nhds V)) :
    V ≤ 0 := by
  have hd1neg : deriv (fun y => -w y) = -deriv w := by
    funext y; exact deriv.neg
  have hd2neg : deriv (deriv (fun y => -w y)) = -deriv (deriv w) := by
    rw [hd1neg]; funext y; exact deriv.neg
  have key : 0 ≤ -V := by
    refine boundary_min_deriv2_llimit_nonneg (w := fun y => -w y) (η := η) (V := -V)
      hη hwcont.neg (fun x hx => neg_le_neg (hmax x hx)) ?_ ?_ ?_ ?_
    · intro x hx
      rw [hd1neg]; exact (hd1 x hx).neg
    · intro x hx
      rw [hd1neg, ((hd2 x hx).neg).deriv]; exact (hd2 x hx).neg
    · rw [hd1neg]
      have hsimpa := hw'lim.neg
      first
        | exact hsimpa
        | (have hsimpa := hsimpa; simp only [neg_zero] at hsimpa ⊢; exact hsimpa)
    · rw [hd2neg]
      exact hw''lim.neg
  linarith
end Chemotaxis.Paper2.Lemma31Closure
end
end

section
open MeasureTheory Filter Topology Set
open scoped Topology
noncomputable section
namespace Chemotaxis.IntervalUnderIntegralLeibniz
open Chemotaxis.Paper2.IntervalDomainLpMonotonicity
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- **Choosing a ball inside `(0,T)`.**  If `τ ∈ Ioo 0 T` then there is a
positive radius `δ` with `Metric.ball τ δ ⊆ Ioo 0 T`.  This is the geometric
fact that makes the localization work: on this ball, every time is an interior
time, so the `.2.2.2.1` differentiability conjunct of
`intervalDomainClassicalRegularity` applies at *every* `s` in the ball, giving
the (D1) hypothesis of `intervalIntegral_hasDerivAt_time_of_local`. -/
theorem exists_ball_subset_Ioo
    {τ T : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) T) :
    ∃ δ : ℝ, 0 < δ ∧ Metric.ball τ δ ⊆ Set.Ioo (0 : ℝ) T := by
  have hopen : IsOpen (Set.Ioo (0 : ℝ) T) := isOpen_Ioo
  obtain ⟨δ, hδpos, hsub⟩ := Metric.isOpen_iff.mp hopen τ hτ
  exact ⟨δ, hδpos, hsub⟩
end Chemotaxis.IntervalUnderIntegralLeibniz
end
end

section
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainLpMonotonicity
open Chemotaxis.IntervalDomain
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainEnergyStep
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- The Neumann endpoint contribution vanishes when `f` genuinely satisfies the
Neumann boundary condition (one-sided derivative `0` at both endpoints). -/
theorem intervalDomain_neumannBoundaryTerm_eq_zero
    (test f : intervalDomain.Point → ℝ)
    (hNeuR : intervalDomain.normalDeriv f intervalDomainRightEndpoint = 0)
    (hNeuL : intervalDomain.normalDeriv f intervalDomainLeftEndpoint = 0) :
    intervalDomainNeumannBoundaryTerm test f = 0 := by
  unfold intervalDomainNeumannBoundaryTerm
  rw [hNeuR, hNeuL]
  ring
end Chemotaxis.Paper2.IntervalDomainEnergyStep
end
end

section
open MeasureTheory Set
open scoped Topology Interval
namespace Chemotaxis.Paper2.IntervalDomainEnergyStep
open Chemotaxis.IntervalDomain
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- **Genuine spatial Neumann integration by parts** discharging the `hIBP`
frontier.  Given the `C²`-up-to-boundary regularity of the lifted interval
functions (right-derivatives in the interior, continuity of `lift test` and of
`deriv (lift f)` on `[0,1]`, interval-integrable derivatives) and the boundary
identification of `deriv (lift f)` at the endpoints with the genuine one-sided
`intervalDomainNormalDeriv`, the spatial integration-by-parts identity holds:

  `∫₀¹ test·Δf = intervalDomainNeumannBoundaryTerm test f − ∫₀¹ test'·f'`. -/
theorem intervalDomain_spatial_integrationByParts_identity
    (test f : intervalDomain.Point → ℝ)
    (htest_cont : ContinuousOn (intervalDomainLift test) (Set.Icc 0 1))
    (hf1_cont : ContinuousOn (deriv (intervalDomainLift f)) (Set.Icc 0 1))
    (htest_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivWithinAt (intervalDomainLift test)
        (deriv (intervalDomainLift test) x) (Set.Ioi x) x)
    (hf_deriv2 : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivWithinAt (deriv (intervalDomainLift f))
        (deriv (deriv (intervalDomainLift f)) x) (Set.Ioi x) x)
    (htest1_int :
      IntervalIntegrable (deriv (intervalDomainLift test)) volume 0 1)
    (hf2_int :
      IntervalIntegrable (deriv (deriv (intervalDomainLift f))) volume 0 1)
    (hbdryR :
      deriv (intervalDomainLift f) 1 =
        intervalDomain.normalDeriv f intervalDomainRightEndpoint)
    (hbdryL :
      deriv (intervalDomainLift f) 0 =
        intervalDomain.normalDeriv f intervalDomainLeftEndpoint) :
    intervalDomain.integral (fun x => test x * intervalDomain.laplacian f x) =
      intervalDomainNeumannBoundaryTerm test f -
        intervalDomainDerivativePairIntegral test f := by
  have h01 : (0 : ℝ) ≤ 1 := zero_le_one
  have huIcc : Set.uIcc (0 : ℝ) 1 = Set.Icc 0 1 := Set.uIcc_of_le h01
  -- Mathlib integration by parts (right-derivative form).
  have hIBP :=
    intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDeriv_right
      (u := intervalDomainLift test) (v := deriv (intervalDomainLift f))
      (u' := deriv (intervalDomainLift test))
      (v' := deriv (deriv (intervalDomainLift f)))
      (a := 0) (b := 1)
      (by rw [huIcc]; exact htest_cont)
      (by rw [huIcc]; exact hf1_cont)
      (by rw [min_eq_left h01, max_eq_right h01]; exact htest_deriv)
      (by rw [min_eq_left h01, max_eq_right h01]; exact hf_deriv2)
      htest1_int hf2_int
  -- LHS bridge: the domain integral of `test·Δf` is the parametric integral.
  have hLHS :
      intervalDomain.integral (fun x => test x * intervalDomain.laplacian f x) =
        ∫ y in (0 : ℝ)..1,
          intervalDomainLift test y * deriv (deriv (intervalDomainLift f)) y := by
    change intervalDomainIntegral (fun x => test x * intervalDomainLaplacian f x) = _
    unfold intervalDomainIntegral
    refine intervalIntegral.integral_congr ?_
    intro y hy
    have hy' : y ∈ Set.Icc (0 : ℝ) 1 := huIcc ▸ hy
    simp only [intervalDomainLift, intervalDomainLaplacian, dif_pos hy']
  -- Boundary bridge: the IBP boundary term is `intervalDomainNeumannBoundaryTerm`.
  have e1 : intervalDomainLift test 1 = test intervalDomainRightEndpoint := by
    simp only [intervalDomainLift,
      dif_pos (show (1 : ℝ) ∈ Set.Icc 0 1 from ⟨zero_le_one, le_rfl⟩)]
    rfl
  have e0 : intervalDomainLift test 0 = test intervalDomainLeftEndpoint := by
    simp only [intervalDomainLift,
      dif_pos (show (0 : ℝ) ∈ Set.Icc 0 1 from ⟨le_rfl, zero_le_one⟩)]
    rfl
  have hbdry :
      intervalDomainLift test 1 * deriv (intervalDomainLift f) 1 -
          intervalDomainLift test 0 * deriv (intervalDomainLift f) 0 =
        intervalDomainNeumannBoundaryTerm test f := by
    unfold intervalDomainNeumannBoundaryTerm
    rw [hbdryR, hbdryL, e1, e0]
  -- Pair bridge: the remaining integral is the derivative-pair dissipation.
  have hPair :
      (∫ x in (0 : ℝ)..1,
          deriv (intervalDomainLift test) x * deriv (intervalDomainLift f) x) =
        intervalDomainDerivativePairIntegral test f := rfl
  rw [hLHS, hIBP, hbdry, hPair]
end Chemotaxis.Paper2.IntervalDomainEnergyStep
end

section
open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain MeasureTheory
open scoped Topology
namespace Chemotaxis.Paper2
noncomputable section
open Chemotaxis.Paper2.IntervalDomainEnergyStep
open Chemotaxis.IntervalFullKernelRegularity
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- The lift of a pointwise product is the product of the lifts (everywhere on
`ℝ`). -/
theorem intervalDomainLift_mul (f g : intervalDomain.Point → ℝ) (y : ℝ) :
    intervalDomainLift (fun x => f x * g x) y
      = intervalDomainLift f y * intervalDomainLift g y := by
  unfold intervalDomainLift
  by_cases hy : y ∈ Set.Icc (0 : ℝ) 1 <;> simp [hy]
end
end Chemotaxis.Paper2
end

section
open Chemotaxis.IntervalDomain MeasureTheory
open Chemotaxis.IntervalUnderIntegralLeibniz
open Chemotaxis.Paper2.IntervalDomainLpMonotonicity
open scoped Topology
namespace Chemotaxis.Paper2
noncomputable section
open Chemotaxis.Paper2.IntervalDomainEnergyStep
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- A jointly-continuous space-time field on the open-time/closed-space slab,
restricted to a fixed interior time, is continuous in space on `[0,1]`. -/
theorem intervalDomain_continuousOn_timeSlice
    {g : ℝ → ℝ → ℝ} {T t : ℝ}
    (hg : ContinuousOn (Function.uncurry g)
      (Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1))
    (ht : t ∈ Set.Ioo (0 : ℝ) T) :
    ContinuousOn (fun x => g t x) (Set.Icc (0 : ℝ) 1) := by
  have hmap : ContinuousOn (fun x : ℝ => (t, x)) (Set.Icc (0 : ℝ) 1) :=
    (continuous_const.prodMk continuous_id).continuousOn
  have hsub : Set.MapsTo (fun x : ℝ => (t, x)) (Set.Icc (0 : ℝ) 1)
      (Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1) :=
    fun x hx => Set.mk_mem_prod ht hx
  exact hg.comp hmap hsub
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- A closed time-slab `[t−δ,t+δ] ⊆ (0,T)` together with the open ball, for a
positive radius `δ`. -/
theorem exists_closedSlab_subset
    {t T : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) T) :
    ∃ δ : ℝ, 0 < δ ∧ Metric.ball t δ ⊆ Set.Ioo (0 : ℝ) T ∧
      Set.Icc (t - δ) (t + δ) ⊆ Set.Ioo (0 : ℝ) T := by
  obtain ⟨δ', hδ'pos, hsub'⟩ := exists_ball_subset_Ioo ht
  refine ⟨δ' / 2, by positivity, ?_, ?_⟩
  · exact subset_trans (Metric.ball_subset_ball (by linarith)) hsub'
  · intro x hx
    apply hsub'
    rw [Metric.mem_ball, Real.dist_eq]
    rw [Set.mem_Icc] at hx
    rw [abs_lt]
    constructor <;> linarith [hx.1, hx.2]
end
end Chemotaxis.Paper2
end

section
open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain MeasureTheory
open Chemotaxis.IntervalUnderIntegralLeibniz
open Chemotaxis.Paper2.IntervalDomainLpMonotonicity
open scoped Topology
namespace Chemotaxis.Paper2
noncomputable section
open Chemotaxis.Paper2.IntervalDomainEnergyStep
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
theorem intervalDomainPowerDeriv_integral_eq_timeTerm
    (q : ℝ) (u : ℝ → intervalDomain.Point → ℝ) (t : ℝ) :
    (∫ y in (0 : ℝ)..1, intervalDomainPowerDeriv q u t y) =
      intervalDomain.integral
        (fun x => q * (u t x) ^ (q - 1) * intervalDomain.timeDeriv u t x) := by
  change _ = intervalDomainIntegral _
  unfold intervalDomainIntegral
  refine intervalIntegral.integral_congr (fun y hy => ?_)
  rw [Set.uIcc_of_le (zero_le_one)] at hy
  have hlift : ∀ r : ℝ, intervalDomainLift (u r) y = u r ⟨y, hy⟩ := by
    intro r; simp [intervalDomainLift, hy]
  unfold intervalDomainPowerDeriv
  rw [hlift t, show (fun r : ℝ => intervalDomainLift (u r) y) =
      (fun r : ℝ => u r ⟨y, hy⟩) from funext hlift]
  simp [intervalDomain, intervalDomainLift, hy]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
theorem intervalDomainLpEnergy_eq_powerEnergy_of_pos
    {q t : ℝ} {u : ℝ → intervalDomain.Point → ℝ}
    (hpos : ∀ x : intervalDomain.Point, 0 < u t x) :
    intervalDomainLpEnergy q u t = intervalDomainPowerEnergy q u t := by
  unfold intervalDomainLpEnergy intervalDomainPowerEnergy
  change intervalDomainIntegral (fun x => |u t x| ^ q) = _
  unfold intervalDomainIntegral
  refine intervalIntegral.integral_congr (fun y hy => ?_)
  rw [Set.uIcc_of_le (zero_le_one)] at hy
  simp [intervalDomainLift, hy, abs_of_pos (hpos ⟨y, hy⟩)]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
theorem intervalDomainPowerTimeTerm_eq_scaled_weighted
    (q t : ℝ) (u : ℝ → intervalDomain.Point → ℝ)
    (hpos : ∀ x : intervalDomain.Point, 0 < u t x) :
    intervalDomain.integral
        (fun x => q * (u t x) ^ (q - 1) * intervalDomain.timeDeriv u t x) =
      q * intervalDomain.integral (intervalDomainLpEnergyWeightedTimeTerm q u t) := by
  change intervalDomainIntegral _ = q * intervalDomainIntegral _
  unfold intervalDomainIntegral
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr (fun y hy => ?_)
  rw [Set.uIcc_of_le (zero_le_one)] at hy
  let x : intervalDomain.Point := ⟨y, hy⟩
  have hL : intervalDomainLift
      (fun z => q * (u t z) ^ (q - 1) * intervalDomain.timeDeriv u t z) y =
      q * (u t x) ^ (q - 1) * intervalDomain.timeDeriv u t x := by
    simp [intervalDomainLift, hy, x]
  have hR : intervalDomainLift (intervalDomainLpEnergyWeightedTimeTerm q u t) y =
      intervalDomainLpEnergyWeightedTimeTerm q u t x := by
    simp [intervalDomainLift, hy, x]
  have hpow : (u t x) ^ (q - 2) * u t x = (u t x) ^ (q - 1) := by
    calc
      (u t x) ^ (q - 2) * u t x
          = (u t x) ^ (q - 2) * (u t x) ^ (1 : ℝ) := by
            rw [Real.rpow_one]
      _ = (u t x) ^ ((q - 2) + 1) := by
            rw [← Real.rpow_add (hpos x)]
      _ = (u t x) ^ (q - 1) := by ring_nf
  calc
    intervalDomainLift
        (fun z => q * (u t z) ^ (q - 1) * intervalDomain.timeDeriv u t z) y
        = q * (u t x) ^ (q - 1) * intervalDomain.timeDeriv u t x := hL
    _ = q * intervalDomainLpEnergyWeightedTimeTerm q u t x := by
        unfold intervalDomainLpEnergyWeightedTimeTerm
        rw [abs_of_pos (hpos x), ← hpow]
        ring
    _ = q * intervalDomainLift (intervalDomainLpEnergyWeightedTimeTerm q u t) y := by
        rw [hR]
end
end Chemotaxis.Paper2
end

section
open Chemotaxis.Paper2
open MeasureTheory intervalIntegral
open Chemotaxis.IntervalDomain
open Chemotaxis.PDE Chemotaxis.IntervalEllipticCharacterization
open scoped Topology
namespace Chemotaxis.Paper2
noncomputable section
open Chemotaxis.Paper2 (IsPaper2ClassicalSolution)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- **Open-interior flux integration-by-parts** (the chemotaxis cousin of
`intervalEnergyByParts_open`).  Requires only continuity of `φ, F` on `[0,1]`,
interior `HasDerivAt`, integrability, and the flux endpoint vanishing
`F 0 = F 1 = 0`.  `∫₀¹ φ·F' = − ∫₀¹ φ'·F`. -/
theorem intervalFluxByParts_open
    {φ φ' F F' : ℝ → ℝ}
    (hφ_cont : ContinuousOn φ (Set.uIcc (0 : ℝ) 1))
    (hF_cont : ContinuousOn F (Set.uIcc (0 : ℝ) 1))
    (hφ : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt φ (φ' x) x)
    (hF : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt F (F' x) x)
    (hφ'int : IntervalIntegrable φ' MeasureTheory.volume 0 1)
    (hF'int : IntervalIntegrable F' MeasureTheory.volume 0 1)
    (hbc0 : F 0 = 0) (hbc1 : F 1 = 0) :
    (∫ x in (0 : ℝ)..1, φ x * F' x) = - ∫ x in (0 : ℝ)..1, φ' x * F x := by
  classical
  have hmm : Set.Ioo (min (0:ℝ) 1) (max 0 1) = Set.Ioo (0:ℝ) 1 := by
    rw [min_eq_left (by norm_num : (0:ℝ) ≤ 1), max_eq_right (by norm_num : (0:ℝ) ≤ 1)]
  have hφ_io : ∀ x ∈ Set.Ioo (min (0:ℝ) 1) (max 0 1), HasDerivAt φ (φ' x) x := by
    rw [hmm]; exact hφ
  have hF_io : ∀ x ∈ Set.Ioo (min (0:ℝ) 1) (max 0 1), HasDerivAt F (F' x) x := by
    rw [hmm]; exact hF
  have hIBP :
      (∫ x in (0:ℝ)..1, φ x * F' x) =
        φ 1 * F 1 - φ 0 * F 0 - ∫ x in (0:ℝ)..1, φ' x * F x :=
    integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      hφ_cont hF_cont hφ_io hF_io hφ'int hF'int
  rw [hIBP, hbc0, hbc1]; ring
end
end Chemotaxis.Paper2
end

section
open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain MeasureTheory
open Chemotaxis.IntervalUnderIntegralLeibniz
open Chemotaxis.Paper2.IntervalDomainLpMonotonicity
open scoped Topology
namespace Chemotaxis.Paper2.IntervalDomainM
noncomputable section
open Chemotaxis.Paper2.IntervalDomainEnergyStep
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
theorem timeDeriv_isGenuine
    {p : CM2Params} {T : ℝ} {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    {x : intervalDomain.Point} (_hx : (x.1 : ℝ) ∈ Set.Ioo (0 : ℝ) 1)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) T) :
    HasDerivAt (fun s : ℝ => u s x) (intervalDomain.timeDeriv u t x) t := by
  have hreg : intervalDomainClassicalRegularity T u v := hsol.regularity
  have hdiff : DifferentiableAt ℝ (fun s : ℝ => u s x) t :=
    (hreg.2.1 x t ht).1.1
  simpa [intervalDomain, intervalDomainClassicalRegularity] using hdiff.hasDerivAt
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
theorem power_hasDerivAt_interior
    {p : CM2Params} {T q : ℝ} {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    {y : ℝ} (hy : y ∈ Set.Ioo (0 : ℝ) 1)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) T) :
    HasDerivAt (fun r => (intervalDomainLift (u r) y) ^ q)
      (intervalDomainPowerDeriv q u s y) s := by
  have hyIcc : y ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hy
  set x : intervalDomain.Point := ⟨y, hyIcc⟩ with hx
  have hlift : ∀ r : ℝ, intervalDomainLift (u r) y = u r x := by
    intro r
    simp [intervalDomainLift, hyIcc, hx]
  have hslice := timeDeriv_isGenuine hsol (x := x) hy hs
  have hpow := hslice.rpow_const (p := q)
    (Or.inl (ne_of_gt (_root_.Chemotaxis.Paper2.IntervalDomainM.u_pos hsol hs.1 hs.2 x)))
  have hfun : (fun r : ℝ => (intervalDomainLift (u r) y) ^ q) =
      fun r : ℝ => (u r x) ^ q := by
    funext r
    rw [hlift r]
  rw [hfun]
  unfold intervalDomainPowerDeriv
  rw [hlift s, show (fun r : ℝ => intervalDomainLift (u r) y) =
      (fun r : ℝ => u r x) from funext hlift]
  refine hpow.congr_deriv ?_
  change deriv (fun r : ℝ => u r x) s * q * u s x ^ (q - 1) =
    q * u s x ^ (q - 1) * deriv (fun r : ℝ => u r x) s
  ring
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
theorem powerDeriv_continuousOn
    {p : CM2Params} {T q : ℝ} {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v) :
    ContinuousOn (Function.uncurry (intervalDomainPowerDeriv q u))
      (Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1) := by
  have hU := hsol.regularity.2.2.2.2.2.2.1
  have hUt := hsol.regularity.2.2.2.2.2.1.1
  have hne : ∀ z ∈ Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1,
      intervalDomainLift (u z.1) z.2 ≠ 0 := by
    intro z hz
    rcases Set.mem_prod.mp hz with ⟨ht, hx⟩
    let x : intervalDomain.Point := ⟨z.2, hx⟩
    have hpos : 0 < u z.1 x := _root_.Chemotaxis.Paper2.IntervalDomainM.u_pos hsol ht.1 ht.2 x
    exact ne_of_gt (by simpa [intervalDomainLift, hx] using hpos)
  have hpow := hU.rpow_const (p := q - 1) (fun z hz => Or.inl (hne z hz))
  have hconst : ContinuousOn (fun _ : ℝ × ℝ => q)
      (Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1) := continuousOn_const
  have hprod := hconst.mul (hpow.mul hUt)
  refine hprod.congr ?_
  intro z hz
  simp [intervalDomainPowerDeriv, Function.uncurry]
  ring
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
theorem power_continuousOn_timeSlice
    {p : CM2Params} {T q t : ℝ} {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht : t ∈ Set.Ioo (0 : ℝ) T) :
    ContinuousOn (fun y => (intervalDomainLift (u t) y) ^ q)
      (Set.Icc (0 : ℝ) 1) := by
  have hU := intervalDomain_continuousOn_timeSlice
    hsol.regularity.2.2.2.2.2.2.1 ht
  exact hU.rpow_const (fun y hy => Or.inl (ne_of_gt (by
    let x : intervalDomain.Point := ⟨y, hy⟩
    have hpos : 0 < u t x := _root_.Chemotaxis.Paper2.IntervalDomainM.u_pos hsol ht.1 ht.2 x
    simpa [intervalDomainLift, hy] using hpos)))
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
theorem powerEnergy_hasDerivAt
    {p : CM2Params} {T q : ℝ} {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) T) :
    HasDerivAt (fun s => intervalDomainPowerEnergy q u s)
      (∫ y in (0 : ℝ)..1, intervalDomainPowerDeriv q u t y) t := by
  obtain ⟨δ, hδ, hball, hIcc⟩ := exists_closedSlab_subset ht
  have hjoint := powerDeriv_continuousOn (q := q) hsol
  have hslab := hjoint.mono (Set.prod_mono hIcc (le_refl _))
  have hslice := intervalDomain_continuousOn_timeSlice hjoint ht
  have hF'_meas : AEStronglyMeasurable
      (intervalDomainPowerDeriv q u t) intervalDomainInteriorMeasure :=
    (hslice.mono Set.Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
  have hF_int : IntervalIntegrable
      (fun y => (intervalDomainLift (u t) y) ^ q) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le zero_le_one]
    exact power_continuousOn_timeSlice (q := q) hsol ht
  have hF_meas : ∀ᶠ s in 𝓝 t,
      AEStronglyMeasurable (fun y => (intervalDomainLift (u s) y) ^ q)
        intervalDomainInteriorMeasure := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact ((power_continuousOn_timeSlice (q := q) hsol hs).mono
      Set.Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
  obtain ⟨bound, hbound_int, h_bound⟩ :=
    exists_bound_of_continuousOn_slab hδ hslab
  have h_diff : ∀ᵐ y ∂intervalDomainInteriorMeasure,
      ∀ s ∈ Metric.ball t δ,
        HasDerivAt (fun r => (intervalDomainLift (u r) y) ^ q)
          (intervalDomainPowerDeriv q u s y) s := by
    refine (ae_restrict_iff' measurableSet_Ioo).2 ?_
    exact Filter.Eventually.of_forall (fun y hy s hs =>
      power_hasDerivAt_interior hsol hy (hball hs))
  exact intervalIntegral_hasDerivAt_time_of_local hδ hF_meas hF_int
    hF'_meas h_bound hbound_int h_diff
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- The Lp time chain rule for a faithful `u ^ m` classical solution. -/
theorem lp_energy_hLpTime
    {p : CM2Params} {T q t : ℝ} {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) :
    deriv (fun τ => intervalDomainLpEnergy q u τ) t =
      q * intervalDomain.integral
        (intervalDomainLpEnergyWeightedTimeTerm q u t) := by
  have hplain0 := powerEnergy_hasDerivAt (q := q) hsol ⟨ht0, htT⟩
  have hplain : HasDerivAt (fun s => intervalDomainPowerEnergy q u s)
      (intervalDomain.integral
        (fun x => q * (u t x) ^ (q - 1) * intervalDomain.timeDeriv u t x)) t :=
    hplain0.congr_deriv (intervalDomainPowerDeriv_integral_eq_timeTerm q u t)
  have heq : (fun s => intervalDomainLpEnergy q u s) =ᶠ[𝓝 t]
      fun s => intervalDomainPowerEnergy q u s := by
    filter_upwards [isOpen_Ioo.mem_nhds ⟨ht0, htT⟩] with s hs
    exact intervalDomainLpEnergy_eq_powerEnergy_of_pos
      (q := q) (u := u) (t := s)
      (fun x => _root_.Chemotaxis.Paper2.IntervalDomainM.u_pos hsol hs.1 hs.2 x)
  have habs := heq.hasDerivAt_iff.mpr hplain
  rw [habs.deriv]
  exact intervalDomainPowerTimeTerm_eq_scaled_weighted q t u
    (fun x => _root_.Chemotaxis.Paper2.IntervalDomainM.u_pos hsol ht0 htT x)
end
end Chemotaxis.Paper2.IntervalDomainM
end

section
open MeasureTheory
open scoped Topology
namespace Chemotaxis.Paper2
open Chemotaxis.IntervalDomain
open Chemotaxis.PDE Chemotaxis.IntervalEllipticCharacterization
open Chemotaxis.Paper2.IntervalDomainEnergyStep
open Chemotaxis.Paper2.IntervalDomainLpMonotonicity
open Chemotaxis.IntervalFullKernelRegularity
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- Continuity of `deriv (lift f)` on the closed `[0,1]` from closed-`C²` and the
genuine endpoint Neumann values `derivWithin (lift f) [0,1] {0,1} = 0`. -/
theorem deriv_intervalDomainLift_continuousOn_Icc_of_regularity
    {f : intervalDomainPoint → ℝ}
    (hf : ContDiffOn ℝ 2 (intervalDomainLift f) (Set.Icc (0 : ℝ) 1))
    (hdw0 : derivWithin (intervalDomainLift f) (Set.Icc (0 : ℝ) 1) 0 = 0)
    (hdw1 : derivWithin (intervalDomainLift f) (Set.Icc (0 : ℝ) 1) 1 = 0) :
    ContinuousOn (deriv (intervalDomainLift f)) (Set.Icc (0:ℝ) 1) := by
  refine (continuousOn_derivWithin_of_contDiffOn_two hf).congr ?_
  intro x hx
  rcases eq_or_lt_of_le hx.1 with hx0 | hx0
  · rw [← hx0, deriv_intervalDomainLift_eq_zero_at_zero, hdw0]
  · rcases eq_or_lt_of_le hx.2 with hx1 | hx1
    · rw [hx1, deriv_intervalDomainLift_eq_zero_at_one, hdw1]
    · exact deriv_eq_derivWithin_interior ⟨hx0, hx1⟩
end Chemotaxis.Paper2
end

section
open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain MeasureTheory Set
open scoped Topology
namespace Chemotaxis.Paper2
noncomputable section
open Chemotaxis.Paper2.IntervalDomainEnergyStep
open Chemotaxis.IntervalEllipticCharacterization
open Chemotaxis.IntervalFullKernelRegularity
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
theorem intervalDomainLift_laplacian_intervalIntegrable_of_contDiffOn
    {f : intervalDomain.Point → ℝ}
    (hf : ContDiffOn ℝ 2 (intervalDomainLift f) (Set.Icc (0 : ℝ) 1)) :
    IntervalIntegrable
      (intervalDomainLift (fun x => intervalDomain.laplacian f x))
      volume 0 1 := by
  have hderiv2 :
      IntervalIntegrable (deriv (deriv (intervalDomainLift f))) volume 0 1 :=
    intervalIntegrable_deriv_deriv_of_contDiffOn_two hf
  refine hderiv2.congr_ae ?_
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
  have hne1 : ∀ᵐ y ∂volume, y ≠ (1 : ℝ) := by
    have heq : {y : ℝ | ¬ y ≠ 1} = {(1 : ℝ)} := by
      ext y
      simp
    rw [ae_iff, heq]
    exact Real.volume_singleton
  filter_upwards [hne1] with y hyne hymem
  rw [Set.uIoc_of_le zero_le_one] at hymem
  have hyIoo : y ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨hymem.1, lt_of_le_of_ne hymem.2 hyne⟩
  have hyIcc : y ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hyIoo
  simp only [intervalDomainLift, hyIcc, dif_pos]
  change deriv (fun y => deriv (intervalDomainLift f) y) y =
    intervalDomainLaplacian f ⟨y, hyIcc⟩
  rfl
end
end Chemotaxis.Paper2
end

section
open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain MeasureTheory
open Chemotaxis.IntervalUnderIntegralLeibniz
open Chemotaxis.Paper2.IntervalDomainLpMonotonicity
open scoped Topology
namespace Chemotaxis.Paper2
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
theorem intervalDomain_integral_abs_sub_le_supNorm
    (f g : intervalDomain.Point → ℝ)
    (hf : IntervalIntegrable (intervalDomainLift f) volume 0 1)
    (hg : IntervalIntegrable (intervalDomainLift g) volume 0 1)
    (hbdd : BddAbove (Set.range (fun x : intervalDomain.Point => |f x - g x|))) :
    |intervalDomain.integral f - intervalDomain.integral g| ≤
      intervalDomain.supNorm (fun x => f x - g x) := by
  classical
  change |intervalDomainIntegral f - intervalDomainIntegral g| ≤
    intervalDomainSupNorm (fun x => f x - g x)
  have hsub :
      intervalDomainIntegral f - intervalDomainIntegral g =
        ∫ y in (0 : ℝ)..1, (intervalDomainLift f y - intervalDomainLift g y) := by
    unfold intervalDomainIntegral
    rw [intervalIntegral.integral_sub hf hg]
  rw [hsub]
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := 1)
    (C := intervalDomainSupNorm (fun x => f x - g x))
    (f := fun y => intervalDomainLift f y - intervalDomainLift g y) (by
      intro y hyu
      rw [Set.uIoc_of_le (zero_le_one)] at hyu
      have hy : y ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt hyu.1, hyu.2⟩
      have hle :
          |f ⟨y, hy⟩ - g ⟨y, hy⟩| ≤
            intervalDomainSupNorm (fun x => f x - g x) := by
        unfold intervalDomainSupNorm
        exact le_csSup hbdd ⟨⟨y, hy⟩, rfl⟩
      simpa [intervalDomainLift, hy, Real.norm_eq_abs] using hle)
  simpa using hnorm
end
end Chemotaxis.Paper2
end

section
open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain MeasureTheory Set
open scoped Topology
namespace Chemotaxis.Paper2.IntervalDomainM
noncomputable section
open Chemotaxis.Paper2.IntervalDomainEnergyStep
open Chemotaxis.IntervalEllipticCharacterization
open Chemotaxis.IntervalFullKernelRegularity
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
theorem diffusionTest_lift_eq_on_Icc
    {p : CM2Params} {T t pExp : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) :
    Set.EqOn
      (intervalDomainLift (intervalDomainLpDiffusionTest pExp u t))
      (fun y => (intervalDomainLift (u t) y) ^ (pExp - 2) *
        intervalDomainLift (u t) y)
      (Set.Icc (0 : ℝ) 1) := by
  intro y hy
  have hpos : 0 < u t (⟨y, hy⟩ : intervalDomain.Point) :=
    _root_.Chemotaxis.Paper2.IntervalDomainM.u_pos hsol ht0 htT ⟨y, hy⟩
  simp [intervalDomainLift, intervalDomainLpDiffusionTest, hy, abs_of_pos hpos]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
theorem diffusionTest_contDiffOn_two
    {p : CM2Params} {T t pExp : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) :
    ContDiffOn ℝ 2
      (intervalDomainLift (intervalDomainLpDiffusionTest pExp u t))
      (Set.Icc (0 : ℝ) 1) := by
  have hCu : ContDiffOn ℝ 2 (intervalDomainLift (u t)) (Set.Icc 0 1) :=
    (hsol.regularity.2.2.2.2.1 t ⟨ht0, htT⟩).1.1
  have hne : ∀ y ∈ Set.Icc (0 : ℝ) 1,
      intervalDomainLift (u t) y ≠ 0 :=
    fun y hy => ne_of_gt (lift_u_pos_Icc hsol ht0 htT y hy)
  have hpow : ContDiffOn ℝ 2
      (fun y => (intervalDomainLift (u t) y) ^ (pExp - 2)) (Set.Icc 0 1) :=
    hCu.rpow_const_of_ne hne
  exact (hpow.mul hCu).congr (diffusionTest_lift_eq_on_Icc hsol ht0 htT)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
theorem lift_lp_diffusion_intervalIntegrable
    {p : CM2Params} {T t pExp : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) :
    IntervalIntegrable
      (intervalDomainLift (fun x =>
        intervalDomainLpDiffusionTest pExp u t x *
          intervalDomain.laplacian (u t) x)) volume 0 1 := by
  have hCu : ContDiffOn ℝ 2 (intervalDomainLift (u t)) (Set.Icc 0 1) :=
    (hsol.regularity.2.2.2.2.1 t ⟨ht0, htT⟩).1.1
  have htest : ContinuousOn
      (intervalDomainLift (intervalDomainLpDiffusionTest pExp u t))
      (Set.uIcc (0 : ℝ) 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    exact (diffusionTest_contDiffOn_two hsol ht0 htT).continuousOn
  have hlap := intervalDomainLift_laplacian_intervalIntegrable_of_contDiffOn hCu
  rw [show intervalDomainLift (fun x =>
      intervalDomainLpDiffusionTest pExp u t x *
        intervalDomain.laplacian (u t) x) =
      fun y => intervalDomainLift (intervalDomainLpDiffusionTest pExp u t) y *
        intervalDomainLift (fun x => intervalDomain.laplacian (u t) x) y by
    funext y
    exact intervalDomainLift_mul _ _ y]
  exact hlap.continuousOn_mul htest
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
theorem lift_chemDivM_intervalIntegrable
    {p : CM2Params} {T t : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) :
    IntervalIntegrable
      (intervalDomainLift (intervalDomainChemotaxisDivM p (u t) (v t)))
      volume 0 1 := by
  have hderiv := deriv_fluxM_intervalIntegrable hsol ht0 htT
  refine hderiv.congr_ae ?_
  rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  refine (ae_restrict_iff' measurableSet_Ioc).2 ?_
  exact Filter.Eventually.of_forall fun y hy => by
    have hyIcc : y ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt hy.1, hy.2⟩
    simp only [intervalDomainLift, hyIcc, dif_pos]
    rfl
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
theorem lift_lp_chemotaxisM_intervalIntegrable
    {p : CM2Params} {T t pExp : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) :
    IntervalIntegrable
      (intervalDomainLift (fun x =>
        intervalDomainLpDiffusionTest pExp u t x *
          intervalDomainChemotaxisDivM p (u t) (v t) x)) volume 0 1 := by
  have htest : ContinuousOn
      (intervalDomainLift (intervalDomainLpDiffusionTest pExp u t))
      (Set.uIcc (0 : ℝ) 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    exact (diffusionTest_contDiffOn_two hsol ht0 htT).continuousOn
  have hchem := lift_chemDivM_intervalIntegrable hsol ht0 htT
  rw [show intervalDomainLift (fun x =>
      intervalDomainLpDiffusionTest pExp u t x *
        intervalDomainChemotaxisDivM p (u t) (v t) x) =
      fun y => intervalDomainLift (intervalDomainLpDiffusionTest pExp u t) y *
        intervalDomainLift (intervalDomainChemotaxisDivM p (u t) (v t)) y by
    funext y
    exact intervalDomainLift_mul _ _ y]
  exact hchem.continuousOn_mul htest
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
theorem lift_reaction_continuousOn
    {p : CM2Params} {T t : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) :
    ContinuousOn
      (intervalDomainLift (fun x =>
        u t x * (p.a - p.b * (u t x) ^ p.α)))
      (Set.uIcc (0 : ℝ) 1) := by
  rw [Set.uIcc_of_le zero_le_one]
  have hCu : ContDiffOn ℝ 2 (intervalDomainLift (u t)) (Set.Icc 0 1) :=
    (hsol.regularity.2.2.2.2.1 t ⟨ht0, htT⟩).1.1
  have hne : ∀ y ∈ Set.Icc (0 : ℝ) 1,
      intervalDomainLift (u t) y ≠ 0 :=
    fun y hy => ne_of_gt (lift_u_pos_Icc hsol ht0 htT y hy)
  have hpow := hCu.continuousOn.rpow_const
    (p := p.α) (fun y hy => Or.inl (hne y hy))
  have hca : ContinuousOn (fun _ : ℝ => p.a) (Set.Icc (0 : ℝ) 1) :=
    continuousOn_const
  have hcb : ContinuousOn (fun _ : ℝ => p.b) (Set.Icc (0 : ℝ) 1) :=
    continuousOn_const
  have hcomp : ContinuousOn
      (fun y => intervalDomainLift (u t) y *
        (p.a - p.b * (intervalDomainLift (u t) y) ^ p.α))
      (Set.Icc (0 : ℝ) 1) :=
    hCu.continuousOn.mul (hca.sub (hcb.mul hpow))
  refine hcomp.congr ?_
  intro y hy
  simp [intervalDomainLift, hy]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
theorem lift_lp_logistic_intervalIntegrable
    {p : CM2Params} {T t pExp : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) :
    IntervalIntegrable
      (intervalDomainLift (fun x =>
        intervalDomainLpDiffusionTest pExp u t x *
          (u t x * (p.a - p.b * (u t x) ^ p.α)))) volume 0 1 := by
  have htest : ContinuousOn
      (intervalDomainLift (intervalDomainLpDiffusionTest pExp u t))
      (Set.uIcc (0 : ℝ) 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    exact (diffusionTest_contDiffOn_two hsol ht0 htT).continuousOn
  have hreact : IntervalIntegrable
      (intervalDomainLift (fun x =>
        u t x * (p.a - p.b * (u t x) ^ p.α))) volume 0 1 :=
    (lift_reaction_continuousOn hsol ht0 htT).intervalIntegrable
  rw [show intervalDomainLift (fun x =>
      intervalDomainLpDiffusionTest pExp u t x *
        (u t x * (p.a - p.b * (u t x) ^ p.α))) =
      fun y => intervalDomainLift (intervalDomainLpDiffusionTest pExp u t) y *
        intervalDomainLift (fun x =>
          u t x * (p.a - p.b * (u t x) ^ p.α)) y by
    funext y
    exact intervalDomainLift_mul _ _ y]
  exact hreact.continuousOn_mul htest
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
theorem pdeIntegral
    {p : CM2Params} {T t pExp : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) :
    intervalDomain.integral (intervalDomainLpEnergyWeightedTimeTerm pExp u t) =
      intervalDomainLpDiffusionIntegral pExp u t -
        p.χ₀ * lpChemotaxisIntegralM p pExp u v t +
          intervalDomainLpLogisticIntegral p pExp u t := by
  classical
  have hA := lift_lp_diffusion_intervalIntegrable (pExp := pExp) hsol ht0 htT
  have hB := lift_lp_chemotaxisM_intervalIntegrable (pExp := pExp) hsol ht0 htT
  have hC := lift_lp_logistic_intervalIntegrable (pExp := pExp) hsol ht0 htT
  have hAB := hA.sub (hB.const_mul p.χ₀)
  let A : ℝ → ℝ := intervalDomainLift (fun x =>
    intervalDomainLpDiffusionTest pExp u t x * intervalDomain.laplacian (u t) x)
  let B : ℝ → ℝ := intervalDomainLift (fun x =>
    intervalDomainLpDiffusionTest pExp u t x *
      intervalDomainChemotaxisDivM p (u t) (v t) x)
  let C : ℝ → ℝ := intervalDomainLift (fun x =>
    intervalDomainLpDiffusionTest pExp u t x *
      (u t x * (p.a - p.b * (u t x) ^ p.α)))
  have hcomb : (∫ y in (0 : ℝ)..1, A y - p.χ₀ * B y + C y) =
      (∫ y in (0 : ℝ)..1, A y) - p.χ₀ * (∫ y in (0 : ℝ)..1, B y) +
        ∫ y in (0 : ℝ)..1, C y := by
    rw [intervalIntegral.integral_add hAB hC,
      intervalIntegral.integral_sub hA (hB.const_mul p.χ₀),
      intervalIntegral.integral_const_mul]
  unfold intervalDomainLpDiffusionIntegral lpChemotaxisIntegralM
    intervalDomainLpLogisticIntegral
  change (∫ y in (0 : ℝ)..1,
      intervalDomainLift (intervalDomainLpEnergyWeightedTimeTerm pExp u t) y) =
    (∫ y in (0 : ℝ)..1, A y) - p.χ₀ * (∫ y in (0 : ℝ)..1, B y) +
      ∫ y in (0 : ℝ)..1, C y
  rw [← hcomb]
  refine intervalIntegral.integral_congr_ae ?_
  have hne1 : ∀ᵐ y ∂volume, y ≠ (1 : ℝ) := by
    rw [ae_iff]
    simp
  filter_upwards [hne1] with y hyne hy
  rw [Set.uIoc_of_le zero_le_one] at hy
  have hyIoo : y ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨hy.1, lt_of_le_of_ne hy.2 hyne⟩
  have hyIcc : y ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hyIoo
  have hx : (⟨y, hyIcc⟩ : intervalDomain.Point) ∈ intervalDomainM.inside := hyIoo
  have hpde := hsol.2.2.2.2.1 t ⟨y, hyIcc⟩ ht0 htT hx
  have hpde' : intervalDomain.timeDeriv u t ⟨y, hyIcc⟩ =
      intervalDomain.laplacian (u t) ⟨y, hyIcc⟩ -
        p.χ₀ * intervalDomainChemotaxisDivM p (u t) (v t) ⟨y, hyIcc⟩ +
          u t ⟨y, hyIcc⟩ *
            (p.a - p.b * (u t ⟨y, hyIcc⟩) ^ p.α) := hpde
  have hlift : ∀ f : intervalDomain.Point → ℝ,
      intervalDomainLift f y = f ⟨y, hyIcc⟩ := by
    intro f
    simp [intervalDomainLift, hyIcc]
  simp only [hlift]
  unfold intervalDomainLpEnergyWeightedTimeTerm
  rw [hpde']
  have hupos : 0 < u t ⟨y, hyIcc⟩ := _root_.Chemotaxis.Paper2.IntervalDomainM.u_pos hsol ht0 htT ⟨y, hyIcc⟩
  simp [A, B, C, intervalDomainLift, intervalDomainLpDiffusionTest,
    hyIcc, abs_of_pos hupos]
  ring
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
theorem diffusion_ibp
    {p : CM2Params} {T t pExp : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) :
    intervalDomainLpDiffusionIntegral pExp u t =
      intervalDomainNeumannBoundaryTerm
          (intervalDomainLpDiffusionTest pExp u t) (u t) -
        intervalDomainLpDiffusionDissipation pExp u t := by
  have ht : t ∈ Set.Ioo (0 : ℝ) T := ⟨ht0, htT⟩
  have hCu : ContDiffOn ℝ 2 (intervalDomainLift (u t)) (Set.Icc 0 1) :=
    (hsol.regularity.2.2.2.2.1 t ht).1.1
  have htestC2 := diffusionTest_contDiffOn_two (pExp := pExp) hsol ht0 htT
  have hd0 := derivWithin_left_zero hsol ht0 htT u (Or.inl rfl)
  have hd1 := derivWithin_right_zero hsol ht0 htT u (Or.inl rfl)
  have htest_cont := htestC2.continuousOn
  have hu1_cont := deriv_intervalDomainLift_continuousOn_Icc_of_regularity
    hCu hd0 hd1
  have htest_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivWithinAt
        (intervalDomainLift (intervalDomainLpDiffusionTest pExp u t))
        (deriv (intervalDomainLift
          (intervalDomainLpDiffusionTest pExp u t)) x) (Set.Ioi x) x :=
    fun x hx => (hasDerivAt_of_contDiffOn_two_interior htestC2 hx).hasDerivWithinAt
  have hu_deriv2 : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivWithinAt (deriv (intervalDomainLift (u t)))
        (deriv (deriv (intervalDomainLift (u t))) x) (Set.Ioi x) x :=
    fun x hx =>
      (hasDerivAt_deriv_of_contDiffOn_two_interior hCu hx).hasDerivWithinAt
  have htest1_int := intervalIntegrable_deriv_of_contDiffOn_two htestC2
  have hu2_int := intervalIntegrable_deriv_deriv_of_contDiffOn_two hCu
  have hbdryR : deriv (intervalDomainLift (u t)) 1 =
      intervalDomain.normalDeriv (u t) intervalDomainRightEndpoint := by
    rw [deriv_intervalDomainLift_eq_zero_at_one (u t)]
    exact (hsol.2.2.2.2.2.2 t intervalDomainRightEndpoint ht0 htT
      rightEndpoint_mem_boundaryM).1.symm
  have hbdryL : deriv (intervalDomainLift (u t)) 0 =
      intervalDomain.normalDeriv (u t) intervalDomainLeftEndpoint := by
    rw [deriv_intervalDomainLift_eq_zero_at_zero (u t)]
    exact (hsol.2.2.2.2.2.2 t intervalDomainLeftEndpoint ht0 htT
      leftEndpoint_mem_boundaryM).1.symm
  exact intervalDomain_spatial_integrationByParts_identity
    (intervalDomainLpDiffusionTest pExp u t) (u t)
    htest_cont hu1_cont htest_deriv hu_deriv2 htest1_int hu2_int hbdryR hbdryL
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
theorem diffusion_test_deriv_eq
    {p : CM2Params} {T t pExp y : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    deriv (intervalDomainLift (intervalDomainLpDiffusionTest pExp u t)) y =
      (pExp - 1) * (intervalDomainLift (u t) y) ^ (pExp - 2) *
        deriv (intervalDomainLift (u t)) y := by
  have ht : t ∈ Set.Ioo (0 : ℝ) T := ⟨ht0, htT⟩
  have hclosed := (hsol.regularity.2.2.2.2.1 t ht).1
  by_cases hy0 : y = 0
  · subst y
    rw [deriv_intervalDomainLift_eq_zero_at_zero (intervalDomainLpDiffusionTest pExp u t),
        hclosed.2.1]
    ring
  by_cases hy1 : y = 1
  · subst y
    rw [deriv_intervalDomainLift_eq_zero_at_one (intervalDomainLpDiffusionTest pExp u t),
        hclosed.2.2]
    ring
  have hyIoo : y ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne hy.1 (fun h => hy0 h.symm), lt_of_le_of_ne hy.2 hy1⟩
  have hu_has : HasDerivAt (intervalDomainLift (u t))
      (deriv (intervalDomainLift (u t)) y) y :=
    hasDerivAt_of_contDiffOn_two_interior hclosed.1 hyIoo
  have hu_pos : 0 < intervalDomainLift (u t) y :=
    lift_u_pos_Icc hsol ht0 htT y (Set.Ioo_subset_Icc_self hyIoo)
  have hpow0 := hu_has.rpow_const (p := pExp - 1)
    (Or.inl (ne_of_gt hu_pos))
  have hpow : HasDerivAt
      (fun z => (intervalDomainLift (u t) z) ^ (pExp - 1))
      (deriv (intervalDomainLift (u t)) y * (pExp - 1) *
        (intervalDomainLift (u t) y) ^ (pExp - 2)) y := by
    refine hpow0.congr_deriv ?_
    ring_nf
  have heq : intervalDomainLift (intervalDomainLpDiffusionTest pExp u t)
      =ᶠ[𝓝 y] fun z => (intervalDomainLift (u t) z) ^ (pExp - 1) := by
    filter_upwards [Ioo_mem_nhds hyIoo.1 hyIoo.2] with z hz
    have hzIcc := Set.Ioo_subset_Icc_self hz
    have hpos : 0 < u t (⟨z, hzIcc⟩ : intervalDomain.Point) :=
      _root_.Chemotaxis.Paper2.IntervalDomainM.u_pos hsol ht0 htT ⟨z, hzIcc⟩
    simp only [intervalDomainLift, hzIcc, dif_pos, intervalDomainLpDiffusionTest,
      abs_of_pos hpos]
    rw [show pExp - 1 = (pExp - 2) + 1 by ring,
      Real.rpow_add hpos, Real.rpow_one]
  have htest := hpow.congr_of_eventuallyEq heq
  rw [htest.deriv]
  ring
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
theorem diffusion_dissipation_eq
    {p : CM2Params} {T t pExp : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) :
    intervalDomainLpDiffusionDissipation pExp u t =
      (pExp - 1) * intervalDomainLpWeightedGradientDissipation pExp u t := by
  unfold intervalDomainLpDiffusionDissipation intervalDomainDerivativePairIntegral
  unfold intervalDomainLpWeightedGradientDissipation
  change (∫ y in (0 : ℝ)..1, _) = (pExp - 1) * intervalDomainIntegral _
  unfold intervalDomainIntegral
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr (fun y hy => ?_)
  rw [Set.uIcc_of_le zero_le_one] at hy
  rw [diffusion_test_deriv_eq (pExp := pExp) hsol ht0 htT hy]
  simp [intervalDomainLift, hy, intervalDomain, intervalDomainGradNorm, sq_abs]
  ring
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
theorem chemotaxis_ibp
    {p : CM2Params} {T t pExp : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) :
    -p.χ₀ * lpChemotaxisIntegralM p pExp u v t =
      p.χ₀ * (pExp - 1) * lpSignedCrossIntegralM p pExp u v t := by
  let test : ℝ → ℝ :=
    intervalDomainLift (intervalDomainLpDiffusionTest pExp u t)
  let F : ℝ → ℝ := intervalFluxM p (u t) (v t)
  have htestC2 := diffusionTest_contDiffOn_two (pExp := pExp) hsol ht0 htT
  have htest_cont : ContinuousOn test (Set.uIcc (0 : ℝ) 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    exact htestC2.continuousOn
  have hF_cont : ContinuousOn F (Set.uIcc (0 : ℝ) 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    exact (fluxM_contDiffOn_Icc hsol ht0 htT).continuousOn
  have htest_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt test (deriv test x) x := by
    intro x hx
    exact ((htestC2.mono Set.Ioo_subset_Icc_self).differentiableOn
      (by norm_num)).differentiableAt (isOpen_Ioo.mem_nhds hx) |>.hasDerivAt
  have hF_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt F (deriv F x) x := by
    intro x hx
    exact ((fluxM_contDiffOn_Ioo hsol ht0 htT).differentiableOn
      (by norm_num)).differentiableAt (isOpen_Ioo.mem_nhds hx) |>.hasDerivAt
  have htest_int := intervalIntegrable_deriv_of_contDiffOn_two htestC2
  have hF_int := deriv_fluxM_intervalIntegrable hsol ht0 htT
  obtain ⟨hF0, hF1⟩ := fluxM_endpoint_zero hsol ht0 htT
  have hibp : (∫ y in (0 : ℝ)..1, test y * deriv F y) =
      -∫ y in (0 : ℝ)..1, deriv test y * F y :=
    intervalFluxByParts_open htest_cont hF_cont htest_deriv hF_deriv
      htest_int hF_int hF0 hF1
  have hchem : lpChemotaxisIntegralM p pExp u v t =
      ∫ y in (0 : ℝ)..1, test y * deriv F y := by
    unfold lpChemotaxisIntegralM
    change intervalDomainIntegral _ = _
    unfold intervalDomainIntegral
    refine intervalIntegral.integral_congr ?_
    intro y hy
    rw [Set.uIcc_of_le zero_le_one] at hy
    have hdiv : intervalDomainLift
        (intervalDomainChemotaxisDivM p (u t) (v t)) y = deriv F y := by
      simp only [intervalDomainLift, hy, dif_pos]
      change deriv (fun z =>
        (intervalDomainLift (u t) z) ^ p.m * deriv (intervalDomainLift (v t)) z /
          (1 + intervalDomainLift (v t) z) ^ p.β) y = deriv F y
      rfl
    calc
      intervalDomainLift (fun x => intervalDomainLpDiffusionTest pExp u t x *
          intervalDomainChemotaxisDivM p (u t) (v t) x) y =
        intervalDomainLift (intervalDomainLpDiffusionTest pExp u t) y *
          intervalDomainLift (intervalDomainChemotaxisDivM p (u t) (v t)) y :=
        intervalDomainLift_mul _ _ y
      _ = test y * deriv F y := by rw [hdiv]
  have hcross : (∫ y in (0 : ℝ)..1, deriv test y * F y) =
      (pExp - 1) * lpSignedCrossIntegralM p pExp u v t := by
    unfold lpSignedCrossIntegralM
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun y hy => ?_)
    rw [Set.uIcc_of_le zero_le_one] at hy
    rw [show deriv test y =
        (pExp - 1) * (intervalDomainLift (u t) y) ^ (pExp - 2) *
          deriv (intervalDomainLift (u t)) y by
      dsimp [test]
      exact diffusion_test_deriv_eq (pExp := pExp) hsol ht0 htT hy]
    have hu := lift_u_pos_Icc hsol ht0 htT y hy
    have hpowers : (intervalDomainLift (u t) y) ^ (pExp - 2) *
        (intervalDomainLift (u t) y) ^ p.m =
          (intervalDomainLift (u t) y) ^ (pExp + p.m - 2) := by
      rw [← Real.rpow_add hu]
      congr 1
      ring
    dsimp [F, intervalFluxM]
    calc
      (pExp - 1) * (intervalDomainLift (u t) y) ^ (pExp - 2) *
          deriv (intervalDomainLift (u t)) y *
          ((intervalDomainLift (u t) y) ^ p.m *
            deriv (intervalDomainLift (v t)) y /
              (1 + intervalDomainLift (v t) y) ^ p.β) =
        (pExp - 1) *
          ((intervalDomainLift (u t) y) ^ (pExp - 2) *
            (intervalDomainLift (u t) y) ^ p.m) *
          deriv (intervalDomainLift (u t)) y *
          deriv (intervalDomainLift (v t)) y /
            (1 + intervalDomainLift (v t) y) ^ p.β := by ring
      _ = (pExp - 1) *
          ((intervalDomainLift (u t) y) ^ (pExp + p.m - 2) *
            deriv (intervalDomainLift (u t)) y *
            deriv (intervalDomainLift (v t)) y /
              (1 + intervalDomainLift (v t) y) ^ p.β) := by
        rw [hpowers]
        ring
  rw [hchem, hibp, hcross]
  ring
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
theorem logistic_exact
    {p : CM2Params} {T t pExp : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) :
    intervalDomainLpLogisticIntegral p pExp u t =
      p.a * intervalDomain.integral (fun x => (u t x) ^ pExp) -
        p.b * intervalDomain.integral (fun x => (u t x) ^ (pExp + p.α)) := by
  have hleft := lift_lp_logistic_intervalIntegrable (pExp := pExp) hsol ht0 htT
  have hpowp : IntervalIntegrable
      (fun y => (intervalDomainLift (u t) y) ^ pExp) volume 0 1 :=
    by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le zero_le_one]
      exact (hsol.regularity.2.2.2.2.1 t ⟨ht0, htT⟩).1.1.continuousOn.rpow_const
        (p := pExp)
        (fun y hy => Or.inl (ne_of_gt (lift_u_pos_Icc hsol ht0 htT y hy)))
  have hpowhigh : IntervalIntegrable
      (fun y => (intervalDomainLift (u t) y) ^ (pExp + p.α)) volume 0 1 :=
    by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le zero_le_one]
      exact (hsol.regularity.2.2.2.2.1 t ⟨ht0, htT⟩).1.1.continuousOn.rpow_const
        (p := pExp + p.α)
        (fun y hy => Or.inl (ne_of_gt (lift_u_pos_Icc hsol ht0 htT y hy)))
  have hpLift :
      (∫ y in (0 : ℝ)..1,
        intervalDomainLift (fun x => (u t x) ^ pExp) y) =
      ∫ y in (0 : ℝ)..1, (intervalDomainLift (u t) y) ^ pExp := by
    refine intervalIntegral.integral_congr (fun y hy => ?_)
    rw [Set.uIcc_of_le zero_le_one] at hy
    simp [intervalDomainLift, hy]
  have hhighLift :
      (∫ y in (0 : ℝ)..1,
        intervalDomainLift (fun x => (u t x) ^ (pExp + p.α)) y) =
      ∫ y in (0 : ℝ)..1, (intervalDomainLift (u t) y) ^ (pExp + p.α) := by
    refine intervalIntegral.integral_congr (fun y hy => ?_)
    rw [Set.uIcc_of_le zero_le_one] at hy
    simp [intervalDomainLift, hy]
  unfold intervalDomainLpLogisticIntegral
  change (∫ y in (0 : ℝ)..1, intervalDomainLift (fun x =>
      intervalDomainLpDiffusionTest pExp u t x *
        (u t x * (p.a - p.b * (u t x) ^ p.α))) y) =
    p.a * (∫ y in (0 : ℝ)..1,
      intervalDomainLift (fun x => (u t x) ^ pExp) y) -
      p.b * (∫ y in (0 : ℝ)..1,
        intervalDomainLift (fun x => (u t x) ^ (pExp + p.α)) y)
  rw [hpLift, hhighLift]
  rw [← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub (hpowp.const_mul p.a)
      (hpowhigh.const_mul p.b)]
  refine intervalIntegral.integral_congr (fun y hy => ?_)
  rw [Set.uIcc_of_le zero_le_one] at hy
  simp only [intervalDomainLift, hy, dif_pos, intervalDomainLpDiffusionTest,
    abs_of_pos (_root_.Chemotaxis.Paper2.IntervalDomainM.u_pos hsol ht0 htT ⟨y, hy⟩)]
  have halg (U : ℝ) (hUpos : 0 < U) :
      U ^ (pExp - 2) * U * (U * (p.a - p.b * U ^ p.α)) =
        p.a * U ^ pExp - p.b * U ^ (pExp + p.α) := by
    have hmul1 : U ^ (pExp - 2) * U = U ^ (pExp - 1) := by
      calc
        U ^ (pExp - 2) * U = U ^ (pExp - 2) * U ^ (1 : ℝ) := by
          rw [Real.rpow_one]
        _ = U ^ ((pExp - 2) + 1) := by rw [Real.rpow_add hUpos]
        _ = U ^ (pExp - 1) := by congr 1; ring
    have h1 : U ^ (pExp - 2) * U * U = U ^ pExp := by
      calc
        U ^ (pExp - 2) * U * U = U ^ (pExp - 1) * U := by rw [hmul1]
        _ = U ^ (pExp - 1) * U ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = U ^ ((pExp - 1) + 1) := by rw [Real.rpow_add hUpos]
        _ = U ^ pExp := by congr 1; ring
    have h2 : U ^ pExp * U ^ p.α = U ^ (pExp + p.α) := by
      rw [← Real.rpow_add hUpos]
    rw [show U ^ (pExp - 2) * U * (U * (p.a - p.b * U ^ p.α)) =
        (U ^ (pExp - 2) * U * U) * (p.a - p.b * U ^ p.α) by ring,
      h1]
    calc
      U ^ pExp * (p.a - p.b * U ^ p.α) =
          p.a * U ^ pExp - p.b * (U ^ pExp * U ^ p.α) := by ring
      _ = p.a * U ^ pExp - p.b * U ^ (pExp + p.α) := by rw [h2]
  exact halg _ (_root_.Chemotaxis.Paper2.IntervalDomainM.u_pos hsol ht0 htT _)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- Exact weighted Lp identity for the published general-`m` equation. -/
theorem weightedLpEnergy_identity
    {p : CM2Params} {T t pExp : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hpExp : pExp ≠ 0)
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) :
    (1 / pExp) * deriv (fun τ => intervalDomainLpEnergy pExp u τ) t +
        (pExp - 1) * intervalDomainLpWeightedGradientDissipation pExp u t +
        p.b * intervalDomain.integral (fun x => (u t x) ^ (pExp + p.α)) =
      p.χ₀ * (pExp - 1) * lpSignedCrossIntegralM p pExp u v t +
        p.a * intervalDomain.integral (fun x => (u t x) ^ pExp) := by
  have htime := lp_energy_hLpTime (q := pExp) hsol ht0 htT
  have hpde := pdeIntegral (pExp := pExp) hsol ht0 htT
  have hibp := diffusion_ibp (pExp := pExp) hsol ht0 htT
  have hdiff := diffusion_dissipation_eq (pExp := pExp) hsol ht0 htT
  have hchem := chemotaxis_ibp (pExp := pExp) hsol ht0 htT
  have hlog := logistic_exact (pExp := pExp) hsol ht0 htT
  have hNeuR : intervalDomain.normalDeriv (u t) intervalDomainRightEndpoint = 0 :=
    (hsol.2.2.2.2.2.2 t intervalDomainRightEndpoint ht0 htT
      rightEndpoint_mem_boundaryM).1
  have hNeuL : intervalDomain.normalDeriv (u t) intervalDomainLeftEndpoint = 0 :=
    (hsol.2.2.2.2.2.2 t intervalDomainLeftEndpoint ht0 htT
      leftEndpoint_mem_boundaryM).1
  have hboundary : intervalDomainNeumannBoundaryTerm
      (intervalDomainLpDiffusionTest pExp u t) (u t) = 0 :=
    intervalDomain_neumannBoundaryTerm_eq_zero _ _ hNeuR hNeuL
  have hscaled : (1 / pExp) *
      deriv (fun τ => intervalDomainLpEnergy pExp u τ) t =
        intervalDomain.integral
          (intervalDomainLpEnergyWeightedTimeTerm pExp u t) := by
    rw [htime]
    field_simp [hpExp]
  rw [hscaled, hpde, hibp, hboundary, zero_sub, hdiff, hlog]
  calc
    -((pExp - 1) * intervalDomainLpWeightedGradientDissipation pExp u t) -
          p.χ₀ * lpChemotaxisIntegralM p pExp u v t +
          (p.a * intervalDomain.integral (fun x => (u t x) ^ pExp) -
            p.b * intervalDomain.integral (fun x => (u t x) ^ (pExp + p.α))) +
          (pExp - 1) * intervalDomainLpWeightedGradientDissipation pExp u t +
          p.b * intervalDomain.integral (fun x => (u t x) ^ (pExp + p.α)) =
        -p.χ₀ * lpChemotaxisIntegralM p pExp u v t +
          p.a * intervalDomain.integral (fun x => (u t x) ^ pExp) := by ring
    _ = p.χ₀ * (pExp - 1) * lpSignedCrossIntegralM p pExp u v t +
          p.a * intervalDomain.integral (fun x => (u t x) ^ pExp) := by
      rw [hchem]
end
end Chemotaxis.Paper2.IntervalDomainM
end

section
open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain Chemotaxis.Paper2 Filter Topology Set
open Chemotaxis.MinPersistenceAtoms
noncomputable section
namespace Chemotaxis.SlowChemotaxis
variable {p : CM2Params} {T t : ℝ} {u v : ℝ → intervalDomainPoint → ℝ}
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- On `(0,1)`, `v_xx = μ v - ν u^γ`. -/
theorem deriv_deriv_signal (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    deriv (deriv (intervalDomainLift (v t))) y =
      p.μ * intervalDomainLift (v t) y - p.ν * intervalDomainLift (u t) y ^ p.γ := by
  have hpv := hsol.pde_v ht0 htT
    (show (⟨y, Ioo_subset_Icc_self hy⟩ : intervalDomainPoint) ∈
      intervalDomainM.inside from hy)
  have hlap : intervalDomainM.laplacian (v t) ⟨y, Ioo_subset_Icc_self hy⟩ =
      deriv (deriv (intervalDomainLift (v t))) y := rfl
  have hu : intervalDomainLift (u t) y = u t ⟨y, Ioo_subset_Icc_self hy⟩ := by
    rw [intervalDomainLift, dif_pos (Ioo_subset_Icc_self hy)]
  have hv : intervalDomainLift (v t) y = v t ⟨y, Ioo_subset_Icc_self hy⟩ := by
    rw [intervalDomainLift, dif_pos (Ioo_subset_Icc_self hy)]
  rw [hlap] at hpv
  rw [hu, hv]
  linarith
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- `v_x` is continuous on `[0,1]`. -/
theorem deriv_signal_continuousOn
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) :
    ContinuousOn (deriv (intervalDomainLift (v t))) (Icc 0 1) :=
  (Chemotaxis.Paper2.IntervalDomainM.deriv_lift_contDiffOn_one_Icc
    (hsol.regularity.2.2.2.2.1 t ⟨ht0, htT⟩).2.1
    (Chemotaxis.Paper2.IntervalDomainM.derivWithin_left_zero hsol ht0 htT v (Or.inr rfl))
    (Chemotaxis.Paper2.IntervalDomainM.derivWithin_right_zero
      hsol ht0 htT v (Or.inr rfl))).continuousOn
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- `v_x` is differentiable in space on `(0,1)`. -/
theorem deriv_signal_differentiableAt
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    DifferentiableAt ℝ (deriv (intervalDomainLift (v t))) y :=
  (contDiffOn_two_hasDerivAt_pair isOpen_Ioo
    (hsol.regularity.1 t ⟨ht0, htT⟩).2 hy).2.differentiableAt
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- If `u ≤ M`, then `v ≤ ν M^γ / μ`. -/
theorem signal_le (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) {M : ℝ}
    (hM : ∀ y ∈ Icc (0 : ℝ) 1, intervalDomainLift (u t) y ≤ M) :
    ∀ x ∈ Icc (0 : ℝ) 1, intervalDomainLift (v t) x ≤ p.ν * M ^ p.γ / p.μ := by
  have ht : t ∈ Ioo (0 : ℝ) T := ⟨ht0, htT⟩
  have hreg := hsol.regularity
  refine elliptic_sup_bound (w := intervalDomainLift (v t))
    (Src := fun y => p.ν * intervalDomainLift (u t) y ^ p.γ) p.hμ
    (hreg.2.2.2.2.1 t ht).2.1.continuousOn
    (fun y hy => (contDiffOn_two_hasDerivAt_pair isOpen_Ioo
      (hreg.1 t ht).2 hy).1.differentiableAt)
    (fun y hy => deriv_signal_differentiableAt hsol ht0 htT hy)
    (fun y hy => deriv_deriv_signal hsol ht0 htT hy) ?_
    (hreg.2.2.2.1 t ht).2.1 (hreg.2.2.2.1 t ht).2.2
  intro y hy
  have hu := (Chemotaxis.Paper2.IntervalDomainM.lift_u_pos_Icc hsol ht0 htT y
    (Ioo_subset_Icc_self hy)).le
  rw [abs_of_nonneg (mul_nonneg p.hν.le (Real.rpow_nonneg hu _))]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hu (hM y (Ioo_subset_Icc_self hy)) p.hγ.le) p.hν.le
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- If `u ≤ M`, then `|v_x| ≤ ν M^γ x`. -/
theorem abs_deriv_signal_le (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) {M : ℝ}
    (hM : ∀ y ∈ Icc (0 : ℝ) 1, intervalDomainLift (u t) y ≤ M) :
    ∀ x ∈ Icc (0 : ℝ) 1,
      |deriv (intervalDomainLift (v t)) x| ≤ p.ν * M ^ p.γ * x := by
  intro x hx
  have hcont := deriv_signal_continuousOn hsol ht0 htT
  have hdiff : DifferentiableOn ℝ (deriv (intervalDomainLift (v t)))
      (interior (Icc 0 1)) := by
    rw [interior_Icc]
    exact fun y hy =>
      (deriv_signal_differentiableAt hsol ht0 htT hy).differentiableWithinAt
  have hzero : deriv (intervalDomainLift (v t)) 0 = 0 :=
    (hsol.regularity.2.2.2.2.1 t ⟨ht0, htT⟩).2.2.1
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have hsecond : ∀ y ∈ interior (Icc (0 : ℝ) 1),
      -(p.ν * M ^ p.γ) ≤ deriv (deriv (intervalDomainLift (v t))) y ∧
        deriv (deriv (intervalDomainLift (v t))) y ≤ p.ν * M ^ p.γ := by
    intro y hy
    rw [interior_Icc] at hy
    have hyI := Ioo_subset_Icc_self hy
    have hu := (Chemotaxis.Paper2.IntervalDomainM.lift_u_pos_Icc hsol ht0 htT y hyI).le
    have hv := Chemotaxis.Paper2.IntervalDomainM.lift_v_nonneg_Icc hsol ht0 htT y hyI
    have hsrc : p.ν * intervalDomainLift (u t) y ^ p.γ ≤ p.ν * M ^ p.γ :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hu (hM y hyI) p.hγ.le) p.hν.le
    have hsrc0 : 0 ≤ p.ν * intervalDomainLift (u t) y ^ p.γ :=
      mul_nonneg p.hν.le (Real.rpow_nonneg hu _)
    have hvle : p.μ * intervalDomainLift (v t) y ≤ p.ν * M ^ p.γ := by
      rw [mul_comm]
      exact (le_div_iff₀ p.hμ).mp (signal_le hsol ht0 htT hM y hyI)
    have hv0 : 0 ≤ p.μ * intervalDomainLift (v t) y := mul_nonneg p.hμ.le hv
    rw [deriv_deriv_signal hsol ht0 htT hy]
    constructor <;> linarith
  have hlow := (convex_Icc (0 : ℝ) 1).mul_sub_le_image_sub_of_le_deriv hcont hdiff
    (fun y hy => (hsecond y hy).1) 0 h0 x hx hx.1
  have hup := (convex_Icc (0 : ℝ) 1).image_sub_le_mul_sub_of_deriv_le hcont hdiff
    (fun y hy => (hsecond y hy).2) 0 h0 x hx hx.1
  rw [hzero, sub_zero, sub_zero] at hlow hup
  rw [abs_le]
  exact ⟨by linarith, hup⟩
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- If `ν u^γ ≤ μ v` on `[0,d]`, then `v_x ≥ 0` on `[0,d]`. -/
theorem deriv_signal_nonneg_near_zero
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) {d : ℝ} (hd : d ≤ 1)
    (hsource : ∀ y ∈ Icc (0 : ℝ) d,
      p.ν * intervalDomainLift (u t) y ^ p.γ ≤ p.μ * intervalDomainLift (v t) y) :
    ∀ x ∈ Icc (0 : ℝ) d, 0 ≤ deriv (intervalDomainLift (v t)) x := by
  intro x hx
  have hsub : Icc (0 : ℝ) d ⊆ Icc 0 1 := Icc_subset_Icc_right hd
  have hzero : deriv (intervalDomainLift (v t)) 0 = 0 :=
    (hsol.regularity.2.2.2.2.1 t ⟨ht0, htT⟩).2.2.1
  have h := (convex_Icc (0 : ℝ) d).mul_sub_le_image_sub_of_le_deriv (C := 0)
    ((deriv_signal_continuousOn hsol ht0 htT).mono hsub)
    (by
      rw [interior_Icc]
      exact fun y hy => (deriv_signal_differentiableAt hsol ht0 htT
        ⟨hy.1, hy.2.trans_le hd⟩).differentiableWithinAt)
    (by
      rw [interior_Icc]
      intro y hy
      rw [deriv_deriv_signal hsol ht0 htT ⟨hy.1, hy.2.trans_le hd⟩]
      exact sub_nonneg.mpr (hsource y (Ioo_subset_Icc_self hy)))
    0 (left_mem_Icc.mpr (hx.1.trans hx.2)) x hx hx.1
  rw [hzero] at h
  linarith
end Chemotaxis.SlowChemotaxis
end
end

section
open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain MeasureTheory Set
open scoped Topology
namespace Chemotaxis.Paper2.IntervalDomainM
noncomputable section
open Chemotaxis.Paper2.IntervalDomainEnergyStep
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
theorem solution_lift_pos_Icc
    {p : CM2Params} {T t : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht : t ∈ Set.Ioo (0 : ℝ) T) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < intervalDomainLift (u t) x := by
  intro x hx
  exact (_root_.Chemotaxis.Paper2.IntervalDomainM.u_pos hsol ht.1 ht.2 ⟨x, hx⟩).trans_eq
    (intervalDomainLift_apply_of_mem (u t) hx).symm
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
theorem powerEnergy_one_eq_mass
    (u : ℝ → intervalDomain.Point → ℝ) (t : ℝ) :
    intervalDomainPowerEnergy 1 u t = intervalDomain.integral (u t) := by
  unfold intervalDomainPowerEnergy intervalDomain intervalDomainIntegral
  apply intervalIntegral.integral_congr
  intro y hy
  simp only [Real.rpow_one]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- The mass is genuinely differentiable at every positive interior time. -/
theorem mass_hasDerivAt
    {p : CM2Params} {T t : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) :
    HasDerivAt (fun τ => intervalDomain.integral (u τ))
      (deriv (fun τ => intervalDomain.integral (u τ)) t) t := by
  have hpow := powerEnergy_hasDerivAt (q := (1 : ℝ)) hsol ⟨ht0, htT⟩
  have hfun : (fun τ => intervalDomainPowerEnergy 1 u τ) =
      fun τ => intervalDomain.integral (u τ) := by
    funext τ
    exact powerEnergy_one_eq_mass u τ
  rw [hfun] at hpow
  exact hpow.differentiableAt.hasDerivAt
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- Exact mass ODE for the faithful `u^m` flux. -/
theorem mass_derivative_eq_logistic
    {p : CM2Params} {T t : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) :
    deriv (fun τ => intervalDomain.integral (u τ)) t =
      p.a * intervalDomain.integral (u t) -
        p.b * intervalDomain.integral (fun x => (u t x) ^ (1 + p.α)) := by
  have henergy := weightedLpEnergy_identity
    (p := p) (T := T) (t := t) (pExp := (1 : ℝ))
    (u := u) (v := v) (by norm_num) hsol ht0 htT
  have hfun : (fun τ => intervalDomainLpEnergy 1 u τ) =ᶠ[𝓝 t]
      fun τ => intervalDomain.integral (u τ) := by
    filter_upwards [isOpen_Ioo.mem_nhds ⟨ht0, htT⟩] with τ hτ
    unfold intervalDomainLpEnergy intervalDomain intervalDomainIntegral
    apply intervalIntegral.integral_congr
    intro y hy
    rw [Set.uIcc_of_le zero_le_one] at hy
    have hpos : 0 < u τ ⟨y, hy⟩ := _root_.Chemotaxis.Paper2.IntervalDomainM.u_pos hsol hτ.1 hτ.2 ⟨y, hy⟩
    simp [intervalDomainLift, hy, abs_of_pos hpos]
  rw [hfun.deriv_eq] at henergy
  simp only [one_div, sub_self, zero_mul, add_zero,
    Real.rpow_one] at henergy
  linarith
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- Exact `HasDerivAt` form of the logistic mass balance. -/
theorem mass_logistic_hasDerivAt
    {p : CM2Params} {T t : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) :
    HasDerivAt (fun τ => intervalDomain.integral (u τ))
      (p.a * intervalDomain.integral (u t) -
        p.b * intervalDomain.integral (fun x => (u t x) ^ (1 + p.α))) t := by
  convert mass_hasDerivAt hsol ht0 htT using 1
  exact (mass_derivative_eq_logistic hsol ht0 htT).symm
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
theorem lift_continuousOn_Icc_of_continuous
    {f : intervalDomainPoint → ℝ} (hf : Continuous f) :
    ContinuousOn (intervalDomainLift f) (Set.Icc (0 : ℝ) 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have heq : (Set.Icc (0 : ℝ) 1).domRestrict (intervalDomainLift f) = f := by
    funext ⟨y, hy⟩
    simp only [Set.domRestrict_apply, intervalDomainLift]
    split_ifs
    exact congr_arg f (Subtype.ext rfl)
  rw [heq]
  exact hf
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
theorem bddAbove_range_abs_diff_of_bddAbove
    {f g : intervalDomain.Point → ℝ}
    (hf : BddAbove (Set.range (fun x => |f x|)))
    (hg : BddAbove (Set.range (fun x => |g x|))) :
    BddAbove (Set.range (fun x => |f x - g x|)) := by
  obtain ⟨Mf, hMf⟩ := hf
  obtain ⟨Mg, hMg⟩ := hg
  refine ⟨Mf + Mg, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact (abs_sub (f x) (g x)).trans
    (add_le_add (hMf ⟨x, rfl⟩) (hMg ⟨x, rfl⟩))
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- The initial sup-norm trace implies convergence of the mass to its initial
value. -/
theorem mass_tendsto_initial
    {p : CM2Params} {T : ℝ}
    {u₀ : intervalDomainPoint → ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hu₀ : PositiveInitialDatum intervalDomainM u₀)
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (htrace : InitialTrace intervalDomainM u₀ u) :
    ∀ ε > 0, ∃ δ > 0, ∀ t, 0 < t → t < δ → t < T →
      |intervalDomain.integral (u t) - intervalDomain.integral u₀| < ε := by
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := htrace ε hε
  refine ⟨δ, hδ_pos, ?_⟩
  intro t ht0 htδ htT
  have ht : t ∈ Set.Ioo (0 : ℝ) T := ⟨ht0, htT⟩
  have hu_cont := solution_lift_continuousOn_Icc hsol ht
  have hu₀_adm :
      BddAbove (Set.range (fun x : intervalDomainPoint => |u₀ x|)) ∧
        Continuous u₀ := by
    simpa [intervalDomainM] using hu₀.admissible
  have hu0_cont := lift_continuousOn_Icc_of_continuous hu₀_adm.2
  have hu_int : IntervalIntegrable (intervalDomainLift (u t)) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    simpa [Set.uIcc_of_le zero_le_one] using hu_cont
  have hu0_int : IntervalIntegrable (intervalDomainLift u₀) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    simpa [Set.uIcc_of_le zero_le_one] using hu0_cont
  have hbdd_diff := bddAbove_range_abs_diff_of_bddAbove
    (solution_slice_abs_bddAbove hsol ht) hu₀_adm.1
  have hle := Chemotaxis.Paper2.intervalDomain_integral_abs_sub_le_supNorm
    (f := u t) (g := u₀) hu_int hu0_int hbdd_diff
  exact lt_of_le_of_lt hle (by
    simpa [intervalDomainM, intervalDomain] using hδ t ht0 htδ)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
theorem mass_pos
    {p : CM2Params} {T t : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht : t ∈ Set.Ioo (0 : ℝ) T) :
    0 < intervalDomain.integral (u t) := by
  unfold intervalDomain intervalDomainIntegral
  exact intervalIntegral.integral_pos (by norm_num)
    (solution_lift_continuousOn_Icc hsol ht)
    (fun y hy => (solution_lift_pos_Icc hsol ht y
      ⟨le_of_lt hy.1, hy.2⟩).le)
    ⟨(1 : ℝ) / 2, ⟨by norm_num, by norm_num⟩,
      solution_lift_pos_Icc hsol ht ((1 : ℝ) / 2)
        ⟨by norm_num, by norm_num⟩⟩
end
end Chemotaxis.Paper2.IntervalDomainM
end

section
open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain Chemotaxis.Paper2 Filter Topology Set
open Chemotaxis.MinPersistenceAtoms
open Chemotaxis.Paper2.IntervalDomainMMinPersistence
open Chemotaxis.Paper2.Lemma31Closure
noncomputable section
namespace Chemotaxis.SlowChemotaxis
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- On `(0,1)` the extension by zero agrees with the function itself. -/
theorem lift_eq_of_mem_Ioo (f : intervalDomainPoint → ℝ) {y : ℝ}
    (hy : y ∈ Ioo (0 : ℝ) 1) :
    intervalDomainLift f y = f ⟨y, Ioo_subset_Icc_self hy⟩ := by
  rw [intervalDomainLift, dif_pos (Ioo_subset_Icc_self hy)]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- On `(0,1)`, `u_xx` equals the value prescribed by the `u` equation. -/
theorem deriv_deriv_lift_eq {p : CM2Params} {T t y : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) (hy : y ∈ Ioo (0 : ℝ) 1) :
    deriv (deriv (intervalDomainLift (u t))) y = prescribedSecondDeriv p u v t y := by
  have hpu := hsol.pde_u ht0 htT
    (show (⟨y, Ioo_subset_Icc_self hy⟩ : intervalDomainPoint) ∈
      intervalDomainM.inside from hy)
  have e_td : intervalDomainM.timeDeriv u t ⟨y, Ioo_subset_Icc_self hy⟩ =
      deriv (fun r => intervalDomainLift (u r) y) t := by
    change deriv (fun r => u r ⟨y, Ioo_subset_Icc_self hy⟩) t = _
    congr 1
    funext r
    rw [lift_eq_of_mem_Ioo (u r) hy]
  have e_lap : intervalDomainM.laplacian (u t) ⟨y, Ioo_subset_Icc_self hy⟩ =
      deriv (deriv (intervalDomainLift (u t))) y := rfl
  have e_cd : intervalDomainM.chemotaxisDiv p (u t) (v t)
      ⟨y, Ioo_subset_Icc_self hy⟩ = classicalChemDivMPhysicalRep p u v t y :=
    intervalDomainMChemotaxisDiv_eq_physicalRep_interior hsol ht0 htT hy
  rw [e_td, e_lap, e_cd, ← lift_eq_of_mem_Ioo (u t) hy] at hpu
  unfold prescribedSecondDeriv
  linarith
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- The prescribed second derivative is continuous on `[0,1]`, endpoints included. -/
theorem prescribedSecondDeriv_continuousOn {p : CM2Params} {T t : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) :
    ContinuousOn (prescribedSecondDeriv p u v t) (Icc 0 1) := by
  have ht : t ∈ Ioo (0 : ℝ) T := ⟨ht0, htT⟩
  obtain ⟨_, _, _, _, hClosed, hJDt, _⟩ := hsol.regularity
  have hU : ContinuousOn (intervalDomainLift (u t)) (Icc 0 1) :=
    (hClosed t ht).1.1.continuousOn
  have hG : ContinuousOn (fun x => deriv (fun r => intervalDomainLift (u r) x) t)
      (Icc 0 1) :=
    hJDt.1.comp (by fun_prop : Continuous fun x : ℝ => (t, x)).continuousOn
      (fun x hx => ⟨ht, hx⟩)
  have hR : ContinuousOn (fun x => intervalDomainLift (u t) x *
      (p.a - p.b * intervalDomainLift (u t) x ^ p.α)) (Icc 0 1) :=
    hU.mul (continuousOn_const.sub (continuousOn_const.mul
      (hU.rpow_const fun _ _ => Or.inr p.hα.le)))
  exact (hG.sub hR).add (continuousOn_const.mul
    (classicalChemDivMPhysicalRep_continuousOn_Icc hsol ht0 htT))
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- Contact inequality.  If a `C²` function `Y` touches `u(t, ·)` from above on `[0,d]` at `x`,
then `u_x = Y'` at `x` and `u_t ≤ Y'' - χ₀ (u^m v_x / (1+v)^β)_x + u (a - b u^α)`.  The
contact point may be `0` or `1` if `Y'` vanishes there. -/
theorem deriv_le_of_contact_above {p : CM2Params} {T t d x : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ} {Y Y₁ Y₂ : ℝ → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) (hd0 : 0 < d) (hd1 : d ≤ 1)
    (hY : ∀ y, HasDerivAt Y (Y₁ y) y) (hY₁ : ∀ y, HasDerivAt Y₁ (Y₂ y) y)
    (hY₂ : Continuous Y₂) (hleft : Y₁ 0 = 0) (hright : x = d → d = 1 ∧ Y₁ 1 = 0)
    (hx : x ∈ Icc 0 d)
    (hle : ∀ y ∈ Icc 0 d, intervalDomainLift (u t) y ≤ Y y)
    (heq : intervalDomainLift (u t) x = Y x) :
    deriv (intervalDomainLift (u t)) x = Y₁ x ∧
      deriv (fun r => intervalDomainLift (u r) x) t ≤
        Y₂ x - p.χ₀ * classicalChemDivMPhysicalRep p u v t x +
          intervalDomainLift (u t) x *
            (p.a - p.b * intervalDomainLift (u t) x ^ p.α) := by
  have ht : t ∈ Ioo (0 : ℝ) T := ⟨ht0, htT⟩
  obtain ⟨hC2, _, _, hNeu, hClosed, _, _⟩ := hsol.regularity
  set U : ℝ → ℝ := intervalDomainLift (u t) with hU
  set H : ℝ → ℝ := prescribedSecondDeriv p u v t with hH
  set W : ℝ → ℝ := fun y => U y - Y y with hW
  have hHcont : ContinuousOn H (Icc 0 1) :=
    prescribedSecondDeriv_continuousOn hsol ht0 htT
  have hUcont : ContinuousOn U (Icc 0 1) := (hClosed t ht).1.1.continuousOn
  have hYcont : Continuous Y :=
    continuous_iff_continuousAt.mpr fun y => (hY y).continuousAt
  have hY₁cont : Continuous Y₁ :=
    continuous_iff_continuousAt.mpr fun y => (hY₁ y).continuousAt
  have hWcont : ContinuousOn W (Icc 0 1) := hUcont.sub hYcont.continuousOn
  have hWx : W x = 0 := sub_eq_zero.mpr heq
  have hWle : ∀ y ∈ Icc 0 d, W y ≤ W x := fun y hy => by
    rw [hWx]; exact sub_nonpos.mpr (hle y hy)
  have hpair : ∀ y ∈ Ioo (0 : ℝ) 1,
      HasDerivAt U (deriv U y) y ∧ HasDerivAt (deriv U) (deriv (deriv U) y) y :=
    fun y hy => contDiffOn_two_hasDerivAt_pair isOpen_Ioo (hC2 t ht).1 hy
  have hW1 : ∀ y ∈ Ioo (0 : ℝ) 1, HasDerivAt W (deriv U y - Y₁ y) y :=
    fun y hy => (hpair y hy).1.sub (hY y)
  have hW2 : ∀ y ∈ Ioo (0 : ℝ) 1, HasDerivAt (deriv W) (H y - Y₂ y) y := by
    intro y hy
    have h := (hpair y hy).2.sub (hY₁ y)
    rw [deriv_deriv_lift_eq hsol ht0 htT hy] at h
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz
    exact (hW1 z hz).deriv
  have hd1W : ∀ y ∈ Ioo (0 : ℝ) 1, HasDerivAt W (deriv W y) y :=
    fun y hy => (hW1 y hy).differentiableAt.hasDerivAt
  have hd2W : ∀ y ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (deriv W) (deriv (deriv W) y) y :=
    fun y hy => (hW2 y hy).differentiableAt.hasDerivAt
  have key : deriv U x = Y₁ x ∧ H x - Y₂ x ≤ 0 := by
    have h01 : (0 : ℝ) < 1 := one_pos
    rcases eq_or_lt_of_le hx.1 with h0 | h0
    · -- the left endpoint
      subst h0
      have hfil : 𝓝[Ioo (0 : ℝ) 1] 0 = 𝓝[>] 0 := nhdsWithin_Ioo_eq_nhdsGT h01
      refine ⟨(hClosed t ht).1.2.1.trans hleft.symm, ?_⟩
      refine boundary_max_deriv2_rlimit_nonpos (w := W) hd0 ?_
        (fun y hy => hWle y (Ioo_subset_Icc_self hy))
        (fun y hy => hd1W y ⟨hy.1, hy.2.trans_le hd1⟩)
        (fun y hy => hd2W y ⟨hy.1, hy.2.trans_le hd1⟩) ?_ ?_
      · refine (hWcont 0 (left_mem_Icc.mpr h01.le)).mono_of_mem_nhdsWithin ?_
        exact Icc_mem_nhdsGE h01
      · have h := (hNeu t ht).1.1.sub
          (hY₁cont.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
        rw [hleft, sub_zero] at h
        refine h.congr' ?_
        rw [← hfil]
        filter_upwards [self_mem_nhdsWithin] with y hy
        exact (hW1 y hy).deriv.symm
      · have h := ((hHcont 0 (left_mem_Icc.mpr h01.le)).sub
          hY₂.continuousWithinAt).tendsto.mono_left
            (nhdsWithin_mono (0 : ℝ) Ioo_subset_Icc_self)
        rw [← hfil]
        refine h.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with y hy
        exact (hW2 y hy).deriv.symm
    · rcases eq_or_lt_of_le hx.2 with hxd | hxd
      · -- the right endpoint
        obtain ⟨hd, hY₁1⟩ := hright hxd
        obtain rfl : x = 1 := hxd.trans hd
        have hfil : 𝓝[Ioo (0 : ℝ) 1] 1 = 𝓝[<] 1 := nhdsWithin_Ioo_eq_nhdsLT h01
        refine ⟨(hClosed t ht).1.2.2.trans hY₁1.symm, ?_⟩
        have hsub : Ioo (1 - 1 : ℝ) 1 ⊆ Ioo 0 1 := by simp
        refine boundary_max_deriv2_llimit_nonpos (w := W) h01 ?_
          (fun y hy => hWle y (hd ▸ Ioo_subset_Icc_self (hsub hy)))
          (fun y hy => hd1W y (hsub hy)) (fun y hy => hd2W y (hsub hy)) ?_ ?_
        · refine (hWcont 1 (right_mem_Icc.mpr h01.le)).mono_of_mem_nhdsWithin ?_
          exact Icc_mem_nhdsLE h01
        · have h := (hNeu t ht).1.2.sub
            (hY₁cont.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio 1)))
          rw [hY₁1, sub_zero] at h
          refine h.congr' ?_
          rw [← hfil]
          filter_upwards [self_mem_nhdsWithin] with y hy
          exact (hW1 y hy).deriv.symm
        · have h := ((hHcont 1 (right_mem_Icc.mpr h01.le)).sub
            hY₂.continuousWithinAt).tendsto.mono_left
              (nhdsWithin_mono (1 : ℝ) Ioo_subset_Icc_self)
          rw [← hfil]
          refine h.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with y hy
          exact (hW2 y hy).deriv.symm
      · -- an interior point
        have hx1 : x ∈ Ioo (0 : ℝ) 1 := ⟨h0, hxd.trans_le hd1⟩
        have hmax : IsLocalMax W x := by
          filter_upwards [Ioo_mem_nhds h0 hxd] with y hy
          exact hWle y (Ioo_subset_Icc_self hy)
        refine ⟨sub_eq_zero.mp ((hW1 x hx1).deriv.symm.trans hmax.deriv_eq_zero), ?_⟩
        refine deriv2_nonpos_of_isLocalMax hmax ?_ (hW2 x hx1)
        filter_upwards [isOpen_Ioo.mem_nhds hx1] with y hy
        exact (hW1 y hy).differentiableAt
  refine ⟨key.1, ?_⟩
  have h := key.2
  rw [hH, prescribedSecondDeriv, ← hU] at h
  linarith
end Chemotaxis.SlowChemotaxis
end
end

section
open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain Chemotaxis.Paper2 Filter Topology Set
open Chemotaxis.Paper2.IntervalDomainMMinPersistence
noncomputable section
namespace Chemotaxis.SlowChemotaxis
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- If `g` is nonnegative on `(0,t]` and `g t = 0`, then `g'(t) ≤ 0`. -/
theorem deriv_nonpos_of_nonneg_left {g : ℝ → ℝ} {g' t : ℝ}
    (hg : HasDerivAt g g' t) (ht0 : 0 < t) (hzero : g t = 0)
    (hnonneg : ∀ s ∈ Ioc 0 t, 0 ≤ g s) : g' ≤ 0 := by
  have h := (hasDerivWithinAt_iff_tendsto_slope' (s := Iio t) (by simp)).mp
    hg.hasDerivWithinAt
  refine le_of_tendsto h ?_
  filter_upwards [Ioo_mem_nhdsLT ht0] with s hs
  rw [slope_def_field, hzero, sub_zero]
  exact div_nonpos_of_nonneg_of_nonpos (hnonneg s ⟨hs.1, hs.2.le⟩)
    (sub_nonpos.mpr hs.2.le)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- At each point of `[0,1]`, a classical solution is differentiable in time. -/
theorem lift_time_differentiableAt {p : CM2Params} {T t x : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht : t ∈ Ioo 0 T) (hx : x ∈ Icc (0 : ℝ) 1) :
    DifferentiableAt ℝ (fun s => intervalDomainLift (u s) x) t := by
  have h := (hsol.regularity.2.1 ⟨x, hx⟩ t ht).1.1
  have he : (fun s => intervalDomainLift (u s) x) = fun s => u s ⟨x, hx⟩ := by
    funext s
    rw [intervalDomainLift, dif_pos hx]
  rw [he]
  exact h
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- Comparison principle.  If `Y` is above `u` at small times and on the right side of
`[0,d]` (or `d = 1` and `Y_x = 0` there), `Y_x = 0` at `0`, and `Y` is a strict
supersolution wherever it touches `u` from above, then `u < Y`. -/
theorem lt_barrier {p : CM2Params} {T T₁ d : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ} {Y Yt Y₁ Y₂ : ℝ → ℝ → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (hT₁ : T₁ ≤ T) (hd0 : 0 < d) (hd1 : d ≤ 1)
    (hY : ContinuousOn (Function.uncurry Y) (Ioo 0 T₁ ×ˢ Icc 0 d))
    (hYt : ∀ t ∈ Ioo 0 T₁, ∀ x ∈ Icc 0 d, HasDerivAt (fun s => Y s x) (Yt t x) t)
    (hY₁ : ∀ t ∈ Ioo 0 T₁, ∀ y, HasDerivAt (Y t) (Y₁ t y) y)
    (hY₂ : ∀ t ∈ Ioo 0 T₁, ∀ y, HasDerivAt (Y₁ t) (Y₂ t y) y)
    (hY₂c : ∀ t ∈ Ioo 0 T₁, Continuous (Y₂ t))
    (hleft : ∀ t ∈ Ioo 0 T₁, Y₁ t 0 = 0)
    (hright : (∀ t ∈ Ioo 0 T₁, intervalDomainLift (u t) d < Y t d) ∨
      (d = 1 ∧ ∀ t ∈ Ioo 0 T₁, Y₁ t 1 = 0))
    (hinit : ∃ δ > 0, ∀ t, 0 < t → t < δ → t < T₁ →
      ∀ x ∈ Icc 0 d, intervalDomainLift (u t) x < Y t x)
    (hstrict : ∀ t ∈ Ioo 0 T₁, ∀ x ∈ Icc 0 d,
      (∀ y ∈ Icc 0 d, intervalDomainLift (u t) y ≤ Y t y) →
      intervalDomainLift (u t) x = Y t x →
      deriv (intervalDomainLift (u t)) x = Y₁ t x →
      Y₂ t x - p.χ₀ * classicalChemDivMPhysicalRep p u v t x +
        intervalDomainLift (u t) x *
          (p.a - p.b * intervalDomainLift (u t) x ^ p.α) < Yt t x) :
    ∀ t ∈ Ioo 0 T₁, ∀ x ∈ Icc 0 d, intervalDomainLift (u t) x < Y t x := by
  intro t₁ ht₁ x₁ hx₁
  by_contra hcon
  have hsub : Ioo 0 T₁ ×ˢ Icc 0 d ⊆ Ioo 0 T ×ˢ Icc (0 : ℝ) 1 :=
    prod_mono (Ioo_subset_Ioo_right hT₁) (Icc_subset_Icc_right hd1)
  have hUcont : ContinuousOn
      (Function.uncurry fun t x => intervalDomainLift (u t) x)
      (Ioo 0 T₁ ×ˢ Icc 0 d) := hsol.regularity.2.2.2.2.2.2.1.mono hsub
  obtain ⟨δ, hδ, hinit⟩ := hinit
  obtain ⟨t, ht, x, hx, hzero, hnonneg⟩ :=
    exists_first_contact (F := fun t x => Y t x - intervalDomainLift (u t) x)
      (hY.sub hUcont) hδ
      (fun s hs hsδ hsT y hy => sub_pos.mpr (hinit s hs hsδ hsT y hy))
      ht₁ hx₁ (sub_nonpos.mpr (not_lt.mp hcon))
  have htT₁ : t ∈ Ioo 0 T₁ := ⟨ht.1, ht.2.trans_lt ht₁.2⟩
  have htT : t ∈ Ioo 0 T := ⟨ht.1, htT₁.2.trans_le hT₁⟩
  have hle : ∀ y ∈ Icc 0 d, intervalDomainLift (u t) y ≤ Y t y :=
    fun y hy => sub_nonneg.mp (hnonneg t (right_mem_Ioc.mpr ht.1) y hy)
  have heq : intervalDomainLift (u t) x = Y t x := (sub_eq_zero.mp hzero).symm
  have hend : x = d → d = 1 ∧ Y₁ t 1 = 0 := by
    intro hxd
    rcases hright with h | h
    · rw [hxd] at heq
      exact absurd heq (h t htT₁).ne
    · exact ⟨h.1, h.2 t htT₁⟩
  obtain ⟨hslope, htime⟩ := deriv_le_of_contact_above hsol ht.1 htT.2 hd0 hd1
    (hY₁ t htT₁) (hY₂ t htT₁) (hY₂c t htT₁) (hleft t htT₁) hend hx hle heq
  have hg : HasDerivAt (fun s => Y s x - intervalDomainLift (u s) x)
      (Yt t x - deriv (fun s => intervalDomainLift (u s) x) t) t :=
    (hYt t htT₁ x hx).sub
      (lift_time_differentiableAt hsol htT ⟨hx.1, hx.2.trans hd1⟩).hasDerivAt
  have hsign := deriv_nonpos_of_nonneg_left hg ht.1 hzero
    (fun s hs => hnonneg s hs x hx)
  have := hstrict t htT₁ x hx hle heq hslope
  linarith
end Chemotaxis.SlowChemotaxis
end
end

section
open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain Chemotaxis.Paper2 Filter Topology Set
open Chemotaxis.Paper2.IntervalDomainM
noncomputable section
namespace Chemotaxis.SlowChemotaxis
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- If `u ≤ 3` on `(0,T₁)`, the initial mass is at least `g₀`, and
`b 3^(1+α) T₁ ≤ g₀ / 4`, then the mass stays at least `g₀ / 2` on `(0,T₁)`. -/
theorem half_mass_le {p : CM2Params} {T T₁ g₀ : ℝ}
    {u₀ : intervalDomainPoint → ℝ} {u v : ℝ → intervalDomainPoint → ℝ}
    (hu₀ : PositiveInitialDatum intervalDomainM u₀)
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (htrace : InitialTrace intervalDomainM u₀ u) (hT₁ : T₁ ≤ T)
    (h3 : ∀ t ∈ Ioo 0 T₁, ∀ x ∈ Icc (0 : ℝ) 1, intervalDomainLift (u t) x ≤ 3)
    (hg₀ : 0 < g₀) (hmass : g₀ ≤ intervalDomain.integral u₀)
    (hrate : p.b * 3 ^ (1 + p.α) * T₁ ≤ g₀ / 4) :
    ∀ t ∈ Ioo 0 T₁, g₀ / 2 ≤ intervalDomain.integral (u t) := by
  intro t ht
  set K : ℝ := p.b * 3 ^ (1 + p.α) with hK
  have hK0 : 0 ≤ K := mul_nonneg p.hb (Real.rpow_nonneg (by norm_num) _)
  obtain ⟨δ, hδ, hclose⟩ := mass_tendsto_initial hu₀ hsol htrace (g₀ / 4) (by linarith)
  obtain ⟨s, hs0, hsmin⟩ := exists_between (lt_min hδ ht.1)
  have hsδ : s < δ := hsmin.trans_le (min_le_left _ _)
  have hst : s < t := hsmin.trans_le (min_le_right _ _)
  have hmem : ∀ r ∈ Icc s t, r ∈ Ioo 0 T₁ :=
    fun r hr => ⟨hs0.trans_le hr.1, hr.2.trans_lt ht.2⟩
  have hder : ∀ r ∈ Icc s t, HasDerivAt (fun τ => intervalDomain.integral (u τ))
      (p.a * intervalDomain.integral (u r) -
        p.b * intervalDomain.integral (fun x => (u r x) ^ (1 + p.α))) r :=
    fun r hr => mass_logistic_hasDerivAt hsol (hmem r hr).1
      ((hmem r hr).2.trans_le hT₁)
  have hlow : ∀ r ∈ interior (Icc s t),
      -K ≤ deriv (fun τ => intervalDomain.integral (u τ)) r := by
    intro r hr
    have hr' := interior_subset hr
    have hrT := hmem r hr'
    rw [(hder r hr').deriv]
    have hpos : 0 < intervalDomain.integral (u r) :=
      mass_pos hsol ⟨hrT.1, hrT.2.trans_le hT₁⟩
    have hpow : intervalDomain.integral (fun x => (u r x) ^ (1 + p.α)) ≤
        3 ^ (1 + p.α) := by
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := (0 : ℝ)) (b := 1) (C := (3 : ℝ) ^ (1 + p.α))
        (f := intervalDomainLift fun x => (u r x) ^ (1 + p.α)) (by
          intro y hy
          rw [uIoc_of_le zero_le_one] at hy
          have hyI : y ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hy
          have hu0 := (solution_lift_pos_Icc hsol ⟨hrT.1, hrT.2.trans_le hT₁⟩ y hyI).le
          have hu3 := h3 r hrT y hyI
          simp only [intervalDomainLift, dif_pos hyI] at hu0 hu3 ⊢
          rw [Real.norm_of_nonneg (Real.rpow_nonneg hu0 _)]
          exact Real.rpow_le_rpow hu0 hu3 (by linarith [p.hα]))
      rw [sub_zero, abs_one, mul_one] at hnorm
      exact (Real.le_norm_self _).trans hnorm
    have h1 := mul_nonneg p.ha hpos.le
    have h2 := mul_le_mul_of_nonneg_left hpow p.hb
    linarith
  have hmvt := (convex_Icc s t).mul_sub_le_image_sub_of_le_deriv
    (fun r hr => (hder r hr).continuousAt.continuousWithinAt)
    (fun r hr => (hder r (interior_subset hr)).differentiableAt.differentiableWithinAt)
    hlow s (left_mem_Icc.mpr hst.le) t (right_mem_Icc.mpr hst.le) hst.le
  have hs := (abs_lt.mp (hclose s hs0 hsδ (hst.trans (ht.2.trans_le hT₁)))).1
  have htime : K * (t - s) ≤ g₀ / 4 :=
    (mul_le_mul_of_nonneg_left (by linarith [ht.2] : t - s ≤ T₁) hK0).trans hrate
  linarith
end Chemotaxis.SlowChemotaxis
end
end

section
open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain Chemotaxis.Paper2 Filter Topology Set
open Chemotaxis.Paper2.IntervalDomainMMinPersistence
noncomputable section
namespace Chemotaxis.SlowChemotaxis
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- The closed-interval form of the chemotaxis term is `fluxDivergence`. -/
theorem physicalRep_eq_fluxDivergence (p : CM2Params)
    (u v : ℝ → intervalDomainPoint → ℝ) (t x : ℝ) :
    classicalChemDivMPhysicalRep p u v t x =
      fluxDivergence p.m p.β p.μ p.ν p.γ
        (intervalDomainLift (u t) x) (deriv (intervalDomainLift (u t)) x)
        (intervalDomainLift (v t) x) (deriv (intervalDomainLift (v t)) x) := rfl
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- If `0 ≤ U ≤ M`, then `U (a - b U^α) ≤ a M`. -/
theorem reaction_le (p : CM2Params) {U M : ℝ} (hU : 0 ≤ U) (hUM : U ≤ M) :
    U * (p.a - p.b * U ^ p.α) ≤ p.a * M := by
  have h1 : 0 ≤ U * (p.b * U ^ p.α) :=
    mul_nonneg hU (mul_nonneg p.hb (Real.rpow_nonneg hU _))
  have h2 : p.a * U ≤ p.a * M := mul_le_mul_of_nonneg_left hUM p.ha
  calc U * (p.a - p.b * U ^ p.α) = p.a * U - U * (p.b * U ^ p.α) := by ring
    _ ≤ p.a * M := by linarith
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- The slope bound is nonnegative. -/
theorem signalSlope_nonneg (p : CM2Params) : 0 ≤ signalSlope p :=
  mul_nonneg p.hν.le (Real.rpow_nonneg (by norm_num) _)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- If `u ≤ 3`, `u_x ≥ 0` and `u^(m-1) u_x ≤ D`, the terms of the `u` equation other than
`u_xx` are at most `lowerOrderBound p D`. -/
theorem lowerOrder_le {p : CM2Params} {T t x D : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ} (hχ : 0 ≤ p.χ₀)
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht : t ∈ Ioo 0 T) (hx : x ∈ Icc (0 : ℝ) 1)
    (h3 : ∀ y ∈ Icc (0 : ℝ) 1, intervalDomainLift (u t) y ≤ 3)
    (hslope : 0 ≤ deriv (intervalDomainLift (u t)) x)
    (hD : intervalDomainLift (u t) x ^ (p.m - 1) *
      deriv (intervalDomainLift (u t)) x ≤ D) :
    -(p.χ₀ * classicalChemDivMPhysicalRep p u v t x) +
      intervalDomainLift (u t) x *
        (p.a - p.b * intervalDomainLift (u t) x ^ p.α) ≤ lowerOrderBound p D := by
  have hU := Chemotaxis.Paper2.IntervalDomainM.lift_u_pos_Icc hsol ht.1 ht.2 x hx
  have hV := Chemotaxis.Paper2.IntervalDomainM.lift_v_nonneg_Icc hsol ht.1 ht.2 x hx
  have hVx : |deriv (intervalDomainLift (v t)) x| ≤ signalSlope p :=
    (abs_deriv_signal_le hsol ht.1 ht.2 h3 x hx).trans
      (mul_le_of_le_one_right (signalSlope_nonneg p) hx.2)
  have hflux := neg_fluxDivergence_le p.hm p.hβ p.hμ.le p.hν.le p.hγ.le
    hU (h3 x hx) hV hVx hslope hD
  have hmul := mul_le_mul_of_nonneg_left hflux hχ
  have hreact := reaction_le p hU.le (h3 x hx)
  rw [physicalRep_eq_fluxDivergence]
  unfold lowerOrderBound
  have hS : p.ν * (3 : ℝ) ^ p.γ = signalSlope p := rfl
  rw [hS] at hmul
  linarith
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- The bound for the lower-order terms is nonnegative. -/
theorem lowerOrderBound_nonneg {p : CM2Params} {D : ℝ} (hχ : 0 ≤ p.χ₀)
    (hD : 0 ≤ D) : 0 ≤ lowerOrderBound p D := by
  have h3 : (0 : ℝ) ≤ 3 ^ p.m := Real.rpow_nonneg (by norm_num) _
  have hS := signalSlope_nonneg p
  have := p.hm
  have := p.hβ
  have := p.ha
  unfold lowerOrderBound
  positivity
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- A solution that starts below `2` stays below `3` on `(0,T₁)` if
`(lowerOrderBound p 0 + 1) T₁ ≤ 1`. -/
theorem lt_three {p : CM2Params} {T T₁ : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ} (hχ : 0 ≤ p.χ₀)
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v) (hT₁ : T₁ ≤ T)
    (hinit : ∃ δ > 0, ∀ t, 0 < t → t < δ → t < T₁ →
      ∀ x ∈ Icc (0 : ℝ) 1, intervalDomainLift (u t) x < 2)
    (hrate : (lowerOrderBound p 0 + 1) * T₁ ≤ 1) :
    ∀ t ∈ Ioo 0 T₁, ∀ x ∈ Icc (0 : ℝ) 1, intervalDomainLift (u t) x < 3 := by
  set K : ℝ := lowerOrderBound p 0 + 1 with hK
  have hK0 : 0 < K := by
    have := lowerOrderBound_nonneg (p := p) hχ le_rfl
    linarith
  have hKt : ∀ t ∈ Ioo 0 T₁, 2 + K * t ≤ 3 := by
    intro t ht
    have := mul_le_mul_of_nonneg_left ht.2.le hK0.le
    linarith
  have hcmp := lt_barrier (d := 1) (Y := fun t _ => 2 + K * t) (Yt := fun _ _ => K)
    (Y₁ := fun _ _ => 0) (Y₂ := fun _ _ => 0) hsol hT₁ one_pos le_rfl
    (by fun_prop)
    (fun t _ _ _ => by
      simpa using ((hasDerivAt_id t).const_mul K).const_add 2)
    (fun t _ y => hasDerivAt_const y _) (fun _ _ y => hasDerivAt_const y _)
    (fun _ _ => continuous_const) (fun _ _ => rfl) (Or.inr ⟨rfl, fun _ _ => rfl⟩)
    (by
      obtain ⟨δ, hδ, h⟩ := hinit
      refine ⟨δ, hδ, fun t ht0 htδ htT x hx => ?_⟩
      have := mul_pos hK0 ht0
      linarith [h t ht0 htδ htT x hx])
    (by
      intro t ht x hx hle _ hslope
      have h := lowerOrder_le (D := 0) hχ hsol ⟨ht.1, ht.2.trans_le hT₁⟩ hx
        (fun y hy => (hle y hy).trans (hKt t ht)) hslope.ge (by rw [hslope, mul_zero])
      linarith)
  intro t ht x hx
  exact (hcmp t ht x hx).trans_le (hKt t ht)
end Chemotaxis.SlowChemotaxis
end
end

section
open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain Chemotaxis.Paper2 Filter Topology Set
open Chemotaxis.Paper2.IntervalDomainMMinPersistence
noncomputable section
namespace Chemotaxis.SlowChemotaxis
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- For `n ≥ 2`, the derivative of `(z₊)^n` is `n (z₊)^(n-1)`. -/
theorem hasDerivAt_max_zero_pow {n : ℕ} (hn : 2 ≤ n) (y : ℝ) :
    HasDerivAt (fun z : ℝ => max 0 z ^ n) (n * max 0 y ^ (n - 1)) y := by
  rcases lt_trichotomy y 0 with hy | rfl | hy
  · rw [max_eq_left hy.le, zero_pow (by omega), mul_zero]
    refine (hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hy] with z hz
    rw [max_eq_left (le_of_lt hz), zero_pow (by omega)]
  · rw [max_self, zero_pow (by omega), mul_zero]
    have hl : HasDerivWithinAt (fun z : ℝ => max 0 z ^ n) 0 (Iic 0) 0 := by
      refine (hasDerivWithinAt_const (0 : ℝ) (Iic 0) (0 : ℝ)).congr ?_ ?_
      · intro z hz
        rw [max_eq_left hz, zero_pow (by omega)]
      · rw [max_self, zero_pow (by omega)]
    have hr : HasDerivWithinAt (fun z : ℝ => max 0 z ^ n) 0 (Ici 0) 0 := by
      have h := (hasDerivAt_pow n (0 : ℝ)).hasDerivWithinAt (s := Ici 0)
      rw [zero_pow (by omega : n - 1 ≠ 0), mul_zero] at h
      refine h.congr ?_ ?_
      · intro z hz
        rw [max_eq_right hz]
      · rw [max_self]
    have h := hl.union hr
    rwa [Iic_union_Ici, hasDerivWithinAt_univ] at h
  · rw [max_eq_right hy.le]
    refine (hasDerivAt_pow n y).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hy] with z hz
    rw [max_eq_right (le_of_lt hz)]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- The ramp is nonnegative. -/
theorem ramp_nonneg (x : ℝ) : 0 ≤ ramp x := le_max_left _ _
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- The ramp is at most `1` on `(-∞, 1/2]`. -/
theorem ramp_le_one {x : ℝ} (hx : x ≤ 1 / 2) : ramp x ≤ 1 :=
  max_le zero_le_one (by linarith)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- The derivative of `ramp^n` for `n ≥ 2`. -/
theorem hasDerivAt_ramp_pow {n : ℕ} (hn : 2 ≤ n) (x : ℝ) :
    HasDerivAt (fun z => ramp z ^ n) (4 * n * ramp x ^ (n - 1)) x := by
  have hin : HasDerivAt (fun z : ℝ => 4 * z - 1) 4 x := by
    simpa using ((hasDerivAt_id x).const_mul 4).sub_const 1
  have h := (hasDerivAt_max_zero_pow hn (4 * x - 1)).comp x hin
  refine h.congr_deriv ?_
  unfold ramp
  ring
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- The drift bound is nonnegative. -/
theorem driftBound_nonneg (p : CM2Params) (j : ℕ) : 0 ≤ driftBound p j :=
  mul_nonneg (Real.rpow_nonneg (by norm_num) _) (by positivity)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- If `j m ≥ 1` and `U ≥ 4 ramp^j`, then `U^(m-1)` times the derivative of `4 ramp^j` is
bounded on `(-∞, 1/2]`.  This controls the drift term for either sign of `v_x`. -/
theorem rpow_mul_ramp_deriv_le {p : CM2Params} {j : ℕ} {U x : ℝ}
    (hm : p.m < 1) (hj : 2 ≤ j) (hjm : 1 ≤ j * p.m) (hx : x ≤ 1 / 2)
    (hU : 4 * ramp x ^ j ≤ U) :
    U ^ (p.m - 1) * (16 * j * ramp x ^ (j - 1)) ≤ driftBound p j := by
  rcases (ramp_nonneg x).eq_or_lt with h0 | hpos
  · rw [← h0, zero_pow (by omega), mul_zero, mul_zero]
    exact driftBound_nonneg p j
  · have hθ : 0 < 4 * ramp x ^ j := by positivity
    have hexp : ramp x ^ ((j : ℝ) * (p.m - 1)) * ramp x ^ (j - 1) =
        ramp x ^ ((j : ℝ) * p.m - 1) := by
      rw [← Real.rpow_natCast (ramp x) (j - 1), ← Real.rpow_add hpos,
        Nat.cast_sub (by omega : 1 ≤ j)]
      congr 1
      push_cast
      ring
    calc U ^ (p.m - 1) * (16 * j * ramp x ^ (j - 1))
        ≤ (4 * ramp x ^ j) ^ (p.m - 1) * (16 * j * ramp x ^ (j - 1)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact Real.rpow_le_rpow_of_nonpos hθ hU (by linarith)
      _ = driftBound p j *
            (ramp x ^ ((j : ℝ) * (p.m - 1)) * ramp x ^ (j - 1)) := by
          rw [Real.mul_rpow (by norm_num) (by positivity),
            ← Real.rpow_natCast (ramp x) j, ← Real.rpow_mul hpos.le]
          unfold driftBound
          ring
      _ = driftBound p j * ramp x ^ ((j : ℝ) * p.m - 1) := by rw [hexp]
      _ ≤ driftBound p j * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (driftBound_nonneg p j)
          exact Real.rpow_le_one hpos.le (ramp_le_one hx) (by linarith)
      _ = driftBound p j := mul_one _
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- The growth rate of the barrier is positive. -/
theorem nearZeroRate_pos {p : CM2Params} (hχ : 0 ≤ p.χ₀) (j : ℕ) :
    0 < nearZeroRate p j := by
  have h := lowerOrderBound_nonneg (p := p) hχ (driftBound_nonneg p j)
  unfold nearZeroRate
  positivity
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- If `u` starts below `2ε` on `[0,1/2]` and `u ≤ 3`, then `u < 2ε + L t` on `[0,1/4]`, where
`L = nearZeroRate p j` depends only on the parameters and `j`. -/
theorem lt_near_zero {p : CM2Params} {T T₁ ε : ℝ} {j : ℕ}
    {u v : ℝ → intervalDomainPoint → ℝ} (hχ : 0 ≤ p.χ₀) (hm : p.m < 1)
    (hj : 3 ≤ j) (hjm : 1 ≤ j * p.m) (hε : 0 < ε)
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v) (hT₁ : T₁ ≤ T)
    (h3 : ∀ t ∈ Ioo 0 T₁, ∀ x ∈ Icc (0 : ℝ) 1, intervalDomainLift (u t) x ≤ 3)
    (hinit : ∃ δ > 0, ∀ t, 0 < t → t < δ → t < T₁ →
      ∀ x ∈ Icc (0 : ℝ) (1 / 2), intervalDomainLift (u t) x < 2 * ε) :
    ∀ t ∈ Ioo 0 T₁, ∀ x ∈ Icc (0 : ℝ) (1 / 4),
      intervalDomainLift (u t) x < 2 * ε + nearZeroRate p j * t := by
  set L : ℝ := nearZeroRate p j with hL
  have hL0 : 0 < L := nearZeroRate_pos hχ j
  have hcont : Continuous ramp := by unfold ramp; fun_prop
  have hcmp := lt_barrier (d := 1 / 2)
    (Y := fun t x => 2 * ε + L * t + 4 * ramp x ^ j) (Yt := fun _ _ => L)
    (Y₁ := fun _ x => 16 * j * ramp x ^ (j - 1))
    (Y₂ := fun _ x => 64 * j * ((j - 1 : ℕ) : ℝ) * ramp x ^ (j - 1 - 1))
    hsol hT₁ (by norm_num) (by norm_num)
    (by
      apply Continuous.continuousOn
      unfold Function.uncurry
      fun_prop)
    (fun t _ x _ => by
      simpa using (((hasDerivAt_id t).const_mul L).const_add (2 * ε)).add_const
        (4 * ramp x ^ j))
    (fun t _ y =>
      (((hasDerivAt_ramp_pow (by omega : 2 ≤ j) y).const_mul 4).const_add
        (2 * ε + L * t)).congr_deriv (by ring))
    (fun t _ y =>
      ((hasDerivAt_ramp_pow (by omega : 2 ≤ j - 1) y).const_mul
        (16 * (j : ℝ))).congr_deriv (by ring))
    (fun _ _ => by fun_prop)
    (fun _ _ => by
      have : ramp 0 = 0 := by unfold ramp; norm_num
      rw [this, zero_pow (by omega), mul_zero])
    (Or.inl fun t ht => by
      have h := h3 t ht (1 / 2) (by norm_num)
      have hr : ramp (1 / 2) = 1 := by unfold ramp; norm_num
      have := mul_pos hL0 ht.1
      rw [hr, one_pow]
      linarith)
    (by
      obtain ⟨δ, hδ, h⟩ := hinit
      refine ⟨δ, hδ, fun t ht0 htδ htT x hx => ?_⟩
      have h1 := mul_pos hL0 ht0
      have h2 : 0 ≤ 4 * ramp x ^ j := by
        have := ramp_nonneg x
        positivity
      linarith [h t ht0 htδ htT x hx])
    (by
      intro t ht x hx _ heq hslope
      have hr0 := ramp_nonneg x
      have hr1 := ramp_le_one hx.2
      have hbase : 4 * ramp x ^ j ≤ intervalDomainLift (u t) x := by
        have := mul_pos hL0 ht.1
        rw [heq]
        linarith
      have h := lowerOrder_le (D := driftBound p j) hχ hsol
        ⟨ht.1, ht.2.trans_le hT₁⟩ ⟨hx.1, hx.2.trans (by norm_num)⟩ (h3 t ht)
        (by rw [hslope]; positivity)
        (by
          rw [hslope]
          exact rpow_mul_ramp_deriv_le hm (by omega) hjm hx.2 hbase)
      have hsecond : 64 * j * ((j - 1 : ℕ) : ℝ) * ramp x ^ (j - 1 - 1) ≤
          64 * j * ((j - 1 : ℕ) : ℝ) :=
        mul_le_of_le_one_right (by positivity) (pow_le_one₀ hr0 hr1)
      have hLdef : L = 64 * j * ((j - 1 : ℕ) : ℝ) +
          lowerOrderBound p (driftBound p j) + 1 := rfl
      linarith)
  intro t ht x hx
  have h := hcmp t ht x ⟨hx.1, hx.2.trans (by norm_num)⟩
  have hr : ramp x = 0 := max_eq_left (by linarith [hx.2])
  simp only [hr, zero_pow (by omega : j ≠ 0), mul_zero, add_zero] at h
  exact h
end Chemotaxis.SlowChemotaxis
end
end

section
open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain Chemotaxis.Paper2 Filter Topology Set
open Chemotaxis.Paper2.IntervalDomainMMinPersistence
noncomputable section
namespace Chemotaxis.SlowChemotaxis
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- The second space derivative of `A (x² + r)^k`, bounded by its value in
terms of `s = x² + r`, where `r ≥ 0`. -/
theorem barrier_second_deriv_le {A k s x : ℝ} (hA : 0 ≤ A) (hk : 1 ≤ k)
    (hs : 0 < s) (hxs : x ^ 2 ≤ s) :
    2 * A * k * s ^ (k - 1) + 4 * A * k * (k - 1) * x ^ 2 * s ^ (k - 1 - 1) ≤
      A * k * (4 * k - 2) * s ^ (k - 1) := by
  have hpow : x ^ 2 * s ^ (k - 1 - 1) ≤ s ^ (k - 1) := by
    calc x ^ 2 * s ^ (k - 1 - 1) ≤ s * s ^ (k - 1 - 1) :=
          mul_le_mul_of_nonneg_right hxs (Real.rpow_nonneg hs.le _)
      _ = s ^ (k - 1) := by
          rw [Real.rpow_sub_one hs.ne' (k - 1)]
          field_simp
  have hcoef : 0 ≤ 4 * A * k * (k - 1) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have h := mul_le_mul_of_nonneg_left hpow hcoef
  linarith
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- Let `k m = k - 1` and `A (k (4k - 1) + a) < χ₀ c A^m`.  If the chemotaxis term is at least
`c u^m` on `[0,d]` whenever `u_x ≥ 0`, and `A (x² + τ - t)^k` is above `u` at small times and
at `x = d`, then it stays above `u` on `(0,τ) × [0,d]`. -/
theorem lt_vanishing_barrier {p : CM2Params} {T τ d A k c : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ} (hχ : 0 ≤ p.χ₀)
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v) (hτ : τ ≤ T)
    (hd0 : 0 < d) (hd1 : d ≤ 1) (hdτ : d ^ 2 + τ ≤ 1)
    (hA : 0 < A) (hk : 1 ≤ k) (hkm : k * p.m = k - 1)
    (hAc : A * (k * (4 * k - 1) + p.a) < p.χ₀ * (A ^ p.m * c))
    (hflux : ∀ t ∈ Ioo 0 τ, ∀ x ∈ Icc 0 d,
      0 ≤ deriv (intervalDomainLift (u t)) x →
      intervalDomainLift (u t) x ^ p.m * c ≤ classicalChemDivMPhysicalRep p u v t x)
    (hlateral : ∀ t ∈ Ioo 0 τ, intervalDomainLift (u t) d < A * (d ^ 2) ^ k)
    (hinit : ∃ δ > 0, ∀ t, 0 < t → t < δ → t < τ →
      ∀ x ∈ Icc 0 d, intervalDomainLift (u t) x < A * (x ^ 2 + τ - t) ^ k) :
    ∀ t ∈ Ioo 0 τ, ∀ x ∈ Icc 0 d,
      intervalDomainLift (u t) x < A * (x ^ 2 + τ - t) ^ k := by
  have hk0 : 0 < k := one_pos.trans_le hk
  have hspos : ∀ t ∈ Ioo 0 τ, ∀ x : ℝ, 0 < x ^ 2 + τ - t := by
    intro t ht x
    have := sq_nonneg x
    linarith [ht.2]
  have hsx : ∀ t x : ℝ, HasDerivAt (fun y : ℝ => y ^ 2 + τ - t) (2 * x) x := by
    intro t x
    simpa using ((hasDerivAt_pow 2 x).add_const τ).sub_const t
  refine lt_barrier (d := d) (Y := fun t x => A * (x ^ 2 + τ - t) ^ k)
    (Yt := fun t x => -(A * k * (x ^ 2 + τ - t) ^ (k - 1)))
    (Y₁ := fun t x => 2 * A * k * (x * (x ^ 2 + τ - t) ^ (k - 1)))
    (Y₂ := fun t x => 2 * A * k * (x ^ 2 + τ - t) ^ (k - 1) +
      4 * A * k * (k - 1) * x ^ 2 * (x ^ 2 + τ - t) ^ (k - 1 - 1))
    hsol hτ hd0 hd1 ?_ ?_ ?_ ?_ ?_ ?_ (Or.inl ?_) hinit ?_
  · apply Continuous.continuousOn
    unfold Function.uncurry
    exact continuous_const.mul
      ((by fun_prop : Continuous fun q : ℝ × ℝ => q.2 ^ 2 + τ - q.1).rpow_const
        fun _ => Or.inr hk0.le)
  · intro t ht x _
    have hin : HasDerivAt (fun r : ℝ => x ^ 2 + τ - r) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub (x ^ 2 + τ)
    exact ((hin.rpow_const (p := k) (Or.inl (hspos t ht x).ne')).const_mul
      A).congr_deriv (by ring)
  · intro t ht y
    exact (((hsx t y).rpow_const (p := k) (Or.inl (hspos t ht y).ne')).const_mul
      A).congr_deriv (by ring)
  · intro t ht y
    have h := ((hasDerivAt_id y).mul ((hsx t y).rpow_const (p := k - 1)
      (Or.inl (hspos t ht y).ne'))).const_mul (2 * A * k)
    refine h.congr_deriv ?_
    simp only [id_eq]
    ring
  · intro t ht
    have hc : Continuous fun y : ℝ => y ^ 2 + τ - t := by fun_prop
    exact (continuous_const.mul
        (hc.rpow_const fun y => Or.inl (hspos t ht y).ne')).add
      ((by fun_prop : Continuous fun y : ℝ => 4 * A * k * (k - 1) * y ^ 2).mul
        (hc.rpow_const fun y => Or.inl (hspos t ht y).ne'))
  · intro t _
    simp
  · intro t ht
    refine (hlateral t ht).trans_le ?_
    refine mul_le_mul_of_nonneg_left ?_ hA.le
    exact Real.rpow_le_rpow (sq_nonneg d) (by linarith [ht.2]) hk0.le
  · intro t ht x hx _ heq hslope
    beta_reduce at heq hslope ⊢
    set s : ℝ := x ^ 2 + τ - t with hs
    have hs0 : 0 < s := hspos t ht x
    have hxs : x ^ 2 ≤ s := by linarith [ht.2]
    have hs1 : s ≤ 1 := by
      have : x ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ hx.1 hx.2 2
      linarith [ht.1]
    set P : ℝ := s ^ (k - 1) with hP
    have hP0 : 0 < P := Real.rpow_pos_of_pos hs0 _
    have hslope0 : 0 ≤ deriv (intervalDomainLift (u t)) x := by
      rw [hslope]
      exact mul_nonneg (by positivity) (mul_nonneg hx.1 hP0.le)
    have hfl := hflux t ht x hx hslope0
    have hUm : intervalDomainLift (u t) x ^ p.m = A ^ p.m * P := by
      rw [heq, Real.mul_rpow hA.le (Real.rpow_nonneg hs0.le _),
        ← Real.rpow_mul hs0.le, hkm]
    have hsk : s ^ k ≤ P := Real.rpow_le_rpow_of_exponent_ge hs0 hs1 (by linarith)
    have hreact := reaction_le p (U := intervalDomainLift (u t) x) (M := A * P)
      (by rw [heq]; positivity)
      (by rw [heq]; exact mul_le_mul_of_nonneg_left hsk hA.le)
    have hsecond := barrier_second_deriv_le hA.le hk hs0 hxs
    rw [hUm] at hfl
    have hflχ := mul_le_mul_of_nonneg_left hfl hχ
    have hmain := mul_lt_mul_of_pos_right hAc hP0
    linarith
end Chemotaxis.SlowChemotaxis
end
end

section
open Chemotaxis.PDE
open Chemotaxis.Paper2
open MeasureTheory Set Filter Topology
open scoped Topology Interval
open Chemotaxis.IntervalDomain
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.IntervalNeumannFullKernel (intervalFullSemigroupOperator)
open Chemotaxis.HeatKernelGradientEstimates (heatGradientLinftyLinftyConstant_nonneg)
open Chemotaxis.Paper2.IntervalDomainM
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- The concrete initial sup-norm trace controls every point of a faithful
general-`m` classical slice. -/
theorem intervalDomainM_initialTrace_pointwise_abs_lt_of_classical
    {p : CM2Params} {T : ℝ}
    {u₀ : intervalDomainPoint → ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (htrace : InitialTrace intervalDomainM u₀ u)
    (hu₀b : BddAbove (Set.range (fun x : intervalDomainPoint => |u₀ x|)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ t, 0 < t → t < δ →
      ∀ x : intervalDomainPoint, |u t x - u₀ x| < ε := by
  obtain ⟨δtrace, hδtrace, hsmall⟩ := htrace.eventually_small hε
  refine ⟨min δtrace T, lt_min hδtrace hsol.T_pos, ?_⟩
  intro t ht htδ x
  have httrace : t < δtrace := htδ.trans_le (min_le_left _ _)
  have htT : t < T := htδ.trans_le (min_le_right _ _)
  have hbdd := bddAbove_range_abs_diff_of_bddAbove
    (solution_slice_abs_bddAbove hsol ⟨ht, htT⟩) hu₀b
  have hsup : intervalDomainSupNorm (fun y => u t y - u₀ y) < ε := by
    simpa [intervalDomainM] using hsmall t ht httrace
  exact (le_csSup hbdd ⟨x, rfl⟩).trans_lt hsup
end Chemotaxis.Paper2.IntervalDomainM
end
end

section
open Filter MeasureTheory Set Topology
open scoped Topology Interval
namespace Chemotaxis.Paper3
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalNeumannFullKernel
open Chemotaxis.PDE
open Chemotaxis.Paper2
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
theorem intervalMinimalSignalLower_pos
    (p : CM2Params) {uStar M : ℝ}
    (huStar : 0 < uStar) (hM : 0 < M) :
    0 < intervalMinimalSignalLower p uStar M := by
  have hmoment : 0 < intervalMinimalPowerMassLower p uStar M := by
    unfold intervalMinimalPowerMassLower
    split_ifs
    · exact mul_pos huStar (Real.rpow_pos_of_pos hM _)
    · exact Real.rpow_pos_of_pos huStar p.γ
  exact mul_pos
    (mul_pos (unitIntervalResolverMassGapConstant_pos p) p.hν) hmoment
end
end Chemotaxis.Paper3
end

section
open Filter MeasureTheory Set Topology
open scoped Topology Interval
namespace Chemotaxis.SlowChemotaxis
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalNeumannFullKernel
open Chemotaxis.PDE
open Chemotaxis.Paper2
open Chemotaxis.Paper3
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- The lower bound for the signal is monotone in the mass. -/
theorem intervalMinimalSignalLower_mono (p : CM2Params) {m₁ m₂ M : ℝ}
    (hm₁ : 0 ≤ m₁) (h : m₁ ≤ m₂) (hM : 0 ≤ M) :
    intervalMinimalSignalLower p m₁ M ≤ intervalMinimalSignalLower p m₂ M := by
  unfold intervalMinimalSignalLower
  refine mul_le_mul_of_nonneg_left ?_
    (mul_nonneg (unitIntervalResolverMassGapConstant_pos p).le p.hν.le)
  unfold intervalMinimalPowerMassLower
  split_ifs
  · exact mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hM _)
  · exact Real.rpow_le_rpow hm₁ h p.hγ.le
end
end Chemotaxis.SlowChemotaxis
end

section
open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain Chemotaxis.Paper2 Chemotaxis.Paper3 Filter Topology Set
open Chemotaxis.Paper2.IntervalDomainM
noncomputable section
namespace Chemotaxis.SlowChemotaxis
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- The datum is continuous. -/
theorem stepDatum_continuous (ε : ℝ) : Continuous (stepDatum ε) := by
  unfold stepDatum
  exact continuous_const.add (continuous_const.max
    ((continuous_const.mul continuous_subtype_val).sub continuous_const))
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- The datum is at least `ε`. -/
theorem stepDatum_ge (ε : ℝ) (x : intervalDomainPoint) : ε ≤ stepDatum ε x :=
  le_add_of_nonneg_right (le_max_left _ _)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- The datum is at most `ε + 1`. -/
theorem stepDatum_le (ε : ℝ) (x : intervalDomainPoint) : stepDatum ε x ≤ ε + 1 := by
  have h : max 0 (2 * x.1 - 1) ≤ 1 := max_le zero_le_one (by linarith [x.2.2])
  unfold stepDatum
  linarith
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- The datum is bounded. -/
theorem stepDatum_bddAbove {ε : ℝ} (hε : 0 < ε) :
    BddAbove (range fun x : intervalDomainPoint => |stepDatum ε x|) := by
  refine ⟨ε + 1, ?_⟩
  rintro _ ⟨x, rfl⟩
  beta_reduce
  rw [abs_of_nonneg (hε.le.trans (stepDatum_ge ε x))]
  exact stepDatum_le ε x
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- The datum is continuous and has a positive lower bound on `[0,1]`. -/
theorem stepDatum_paperPositive {ε : ℝ} (hε : 0 < ε) :
    PaperPositiveInitialDatum intervalDomainM (stepDatum ε) :=
  ⟨⟨stepDatum_bddAbove hε, stepDatum_continuous ε⟩, ε, hε, stepDatum_ge ε⟩
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- The datum is admissible and positive on `(0,1)`. -/
theorem stepDatum_positive {ε : ℝ} (hε : 0 < ε) :
    PositiveInitialDatum intervalDomainM (stepDatum ε) :=
  ⟨(stepDatum_paperPositive hε).1, fun x _ => hε.trans_le (stepDatum_ge ε x)⟩
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- The part of the mass that does not depend on `ε` is positive. -/
theorem stepMass_pos : 0 < stepMass :=
  intervalIntegral.integral_pos one_pos (by fun_prop) (fun _ _ => le_max_left _ _)
    ⟨1, right_mem_Icc.mpr zero_le_one, by norm_num⟩
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- The mass of the datum is at least `stepMass`. -/
theorem stepMass_le {ε : ℝ} (hε : 0 < ε) :
    stepMass ≤ intervalDomain.integral (stepDatum ε) := by
  have h : intervalDomain.integral (stepDatum ε) =
      ∫ x in (0 : ℝ)..1, (ε + max 0 (2 * x - 1)) := by
    change (∫ x in (0 : ℝ)..1, intervalDomainLift (stepDatum ε) x) = _
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le zero_le_one] at hx
    simp only [intervalDomainLift, dif_pos hx, stepDatum]
  rw [h]
  refine intervalIntegral.integral_mono_on zero_le_one
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _) fun x _ => ?_
  linarith
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Small positive numbers satisfy finitely many linear smallness conditions. -/
theorem exists_small_time {K₁ K₂ K₃ e₁ e₂ e₃ e₄ : ℝ}
    (h₁ : 0 < e₁) (h₂ : 0 < e₂) (h₃ : 0 < e₃) (h₄ : 0 < e₄) :
    ∃ τ > 0, K₁ * τ < e₁ ∧ K₂ * τ < e₂ ∧ K₃ * τ < e₃ ∧ τ < e₄ := by
  have hlin : ∀ K e : ℝ, 0 < e → ∀ᶠ τ : ℝ in 𝓝[>] 0, K * τ < e := by
    intro K e he
    have hc : Tendsto (fun τ : ℝ => K * τ) (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun τ : ℝ => K * τ) (𝓝 0) (𝓝 (K * 0)) :=
        (continuous_const.mul continuous_id).tendsto 0
      rw [mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    exact hc.eventually (gt_mem_nhds he)
  have hone := hlin 1 e₄ h₄
  obtain ⟨τ, hτ1, hτ2, hτ3, hτ4, hτ0⟩ := ((hlin K₁ e₁ h₁).and ((hlin K₂ e₂ h₂).and
    ((hlin K₃ e₃ h₃).and (hone.and self_mem_nhdsWithin)))).exists
  exact ⟨τ, hτ0, hτ1, hτ2, hτ3, by rwa [one_mul] at hτ4⟩
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- At a point of `[0,1]`, the extension by zero equals the function. -/
theorem lift_coe (f : intervalDomainPoint → ℝ) (z : intervalDomainPoint) :
    intervalDomainLift f z.1 = f z := by
  have hz : z.1 ∈ Icc (0 : ℝ) 1 := z.2
  unfold intervalDomainLift
  rw [dif_pos hz]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- At small times the solution is below `2`, and below `3ε/2` on `[0,1/2]`. -/
theorem exists_start {p : CM2Params} {T ε : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ} (hε : 0 < ε) (hε1 : 2 * ε < 1)
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (htrace : InitialTrace intervalDomainM (stepDatum ε) u) :
    ∃ δ > 0, ∀ t, 0 < t → t < δ →
      (∀ x ∈ Icc (0 : ℝ) 1, intervalDomainLift (u t) x < 2) ∧
      ∀ x ∈ Icc (0 : ℝ) (1 / 2), intervalDomainLift (u t) x < 3 / 2 * ε := by
  obtain ⟨δ, hδ, hclose⟩ := intervalDomainM_initialTrace_pointwise_abs_lt_of_classical
    hsol htrace (stepDatum_bddAbove hε) (half_pos hε)
  refine ⟨δ, hδ, fun t ht0 htδ => ⟨fun x hx => ?_, fun x hx => ?_⟩⟩
  · have h := (abs_lt.mp (hclose t ht0 htδ ⟨x, hx⟩)).2
    have h' := stepDatum_le ε ⟨x, hx⟩
    rw [intervalDomainLift, dif_pos hx]
    linarith
  · have hxI : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1, hx.2.trans (by norm_num)⟩
    have h := (abs_lt.mp (hclose t ht0 htδ ⟨x, hxI⟩)).2
    have h' : stepDatum ε ⟨x, hxI⟩ = ε := by
      unfold stepDatum
      rw [max_eq_left (by linarith [hx.2]), add_zero]
    rw [intervalDomainLift, dif_pos hxI]
    linarith
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- At small times the barrier is above `3ε/2` if `2ε = A τ^k`. -/
theorem exists_barrier_start {A k τ ε : ℝ} (hA : 0 ≤ A) (hk : 0 ≤ k) (hε : 0 < ε)
    (h2ε : 2 * ε = A * τ ^ k) :
    ∃ δ > 0, ∀ t, 0 < t → t < δ → t < τ →
      ∀ x : ℝ, 3 / 2 * ε < A * (x ^ 2 + τ - t) ^ k := by
  have hcont : Continuous fun t : ℝ => A * (τ - t) ^ k :=
    continuous_const.mul ((continuous_const.sub continuous_id).rpow_const
      fun _ => Or.inr hk)
  have hlim : Tendsto (fun t : ℝ => A * (τ - t) ^ k) (𝓝 0) (𝓝 (A * τ ^ k)) := by
    simpa using hcont.tendsto 0
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
    (hlim.eventually (lt_mem_nhds (by linarith : 3 / 2 * ε < A * τ ^ k)))
  refine ⟨δ, hδ, fun t ht0 htδ htτ x => ?_⟩
  have h1 : 3 / 2 * ε < A * (τ - t) ^ k := hball (by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht0]
    exact htδ)
  refine h1.trans_le (mul_le_mul_of_nonneg_left ?_ hA)
  exact Real.rpow_le_rpow (by linarith) (by linarith [sq_nonneg x]) hk
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- The signal is bounded below when the mass is at least `g` and `u ≤ 3`. -/
theorem signal_floor_le {p : CM2Params} {T t g : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v) (ht : t ∈ Ioo 0 T)
    (h3 : ∀ x ∈ Icc (0 : ℝ) 1, intervalDomainLift (u t) x ≤ 3) (hg : 0 ≤ g)
    (hmass : g ≤ intervalDomain.integral (u t)) :
    ∀ y ∈ Icc (0 : ℝ) 1,
      intervalMinimalSignalLower p g 3 ≤ intervalDomainLift (v t) y := by
  intro y hy
  refine (intervalMinimalSignalLower_mono p hg hmass (by norm_num)).trans ?_
  refine signal_lower_of_mass_upper p hsol ht (by norm_num) rfl (fun z => ?_) y hy
  rw [← lift_coe (u t) z]
  exact h3 z.1 z.2
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Near `0` the chemotaxis term is at least a positive multiple of `u^m`. -/
theorem flux_lower_near_zero {p : CM2Params} {T t x d v₀ κ η : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v) (ht : t ∈ Ioo 0 T)
    (h3 : ∀ y ∈ Icc (0 : ℝ) 1, intervalDomainLift (u t) y ≤ 3)
    (hfloor : ∀ y ∈ Icc (0 : ℝ) 1, v₀ ≤ intervalDomainLift (v t) y)
    (hκ : 0 < κ) (hκv : p.μ * v₀ = 4 * κ) (hη : p.ν * η ^ p.γ = 2 * κ)
    (hd1 : d ≤ 1) (hdκ : p.β * (signalSlope p * d) ^ 2 ≤ κ)
    (hsmall : ∀ y ∈ Icc 0 d, intervalDomainLift (u t) y ≤ η)
    (hx : x ∈ Icc 0 d) (hslope : 0 ≤ deriv (intervalDomainLift (u t)) x) :
    intervalDomainLift (u t) x ^ p.m *
        ((1 + signalSlope p / p.μ) ^ (-p.β) * κ) ≤
      IntervalDomainMMinPersistence.classicalChemDivMPhysicalRep p u v t x := by
  have hxI : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1, hx.2.trans hd1⟩
  have hsource : ∀ y ∈ Icc 0 d, 2 * κ ≤ p.μ * intervalDomainLift (v t) y -
      p.ν * intervalDomainLift (u t) y ^ p.γ := by
    intro y hy
    have hyI : y ∈ Icc (0 : ℝ) 1 := ⟨hy.1, hy.2.trans hd1⟩
    have h1 := mul_le_mul_of_nonneg_left (hfloor y hyI) p.hμ.le
    have h2 : p.ν * intervalDomainLift (u t) y ^ p.γ ≤ p.ν * η ^ p.γ :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
        (lift_u_pos_Icc hsol ht.1 ht.2 y hyI).le (hsmall y hy) p.hγ.le) p.hν.le
    linarith
  have hVx := deriv_signal_nonneg_near_zero hsol ht.1 ht.2 hd1
    (fun y hy => by linarith [hsource y hy]) x hx
  have hVxle : deriv (intervalDomainLift (v t)) x ≤ signalSlope p * d :=
    ((le_abs_self _).trans (abs_deriv_signal_le hsol ht.1 ht.2 h3 x hxI)).trans
      (mul_le_mul_of_nonneg_left hx.2 (signalSlope_nonneg p))
  rw [physicalRep_eq_fluxDivergence]
  refine le_fluxDivergence p.hm p.hβ hκ.le
    (lift_u_pos_Icc hsol ht.1 ht.2 x hxI) (lift_v_nonneg_Icc hsol ht.1 ht.2 x hxI)
    (signal_le hsol ht.1 ht.2 h3 x hxI) hslope hVx (hsource x hx) ?_
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hVx hVxle 2) p.hβ).trans hdκ
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- A solution that exists past time `τ` cannot stay below a barrier that
vanishes at `(τ, 0)`. -/
theorem false_of_lt_barrier_at_zero {p : CM2Params} {T τ A k : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (hτ0 : 0 < τ) (hτT : τ < T) (hk : 0 < k)
    (hbar : ∀ t ∈ Ioo 0 τ,
      intervalDomainLift (u t) 0 < A * ((0 : ℝ) ^ 2 + τ - t) ^ k) : False := by
  have h0I : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have hulim : Tendsto (fun t => intervalDomainLift (u t) 0) (𝓝[<] τ)
      (𝓝 (intervalDomainLift (u τ) 0)) :=
    (lift_time_differentiableAt hsol ⟨hτ0, hτT⟩ h0I).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  have hYlim : Tendsto (fun t : ℝ => A * ((0 : ℝ) ^ 2 + τ - t) ^ k)
      (𝓝[<] τ) (𝓝 0) := by
    have h : Continuous fun t : ℝ => A * ((0 : ℝ) ^ 2 + τ - t) ^ k :=
      continuous_const.mul ((continuous_const.sub continuous_id).rpow_const
        fun _ => Or.inr hk.le)
    have h' := (h.tendsto τ).mono_left (nhdsWithin_le_nhds (s := Iio τ))
    have hzero : A * ((0 : ℝ) ^ 2 + τ - τ) ^ k = 0 := by
      rw [zero_pow two_ne_zero, zero_add, sub_self, Real.zero_rpow hk.ne', mul_zero]
    rwa [hzero] at h'
  have hle : intervalDomainLift (u τ) 0 ≤ 0 := by
    refine le_of_tendsto_of_tendsto hulim hYlim ?_
    filter_upwards [Ioo_mem_nhdsLT hτ0] with t ht
    exact (hbar t ht).le
  exact absurd (lift_u_pos_Icc hsol hτ0 hτT 0 h0I) (not_lt.mpr hle)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- The amplitude of the barrier can be chosen small compared with `c`. -/
theorem exists_amplitude {m χ c q k : ℝ} (hχ : 0 < χ) (hc : 0 < c) (hq : 0 < q)
    (hk : k * (1 - m) = 1) : ∃ A > 0, A * q < χ * (A ^ m * c) := by
  have hbase : 0 < χ * c / (2 * q) := div_pos (mul_pos hχ hc) (by linarith)
  obtain ⟨A, hA, hA1m⟩ : ∃ A > 0, A ^ (1 - m) = χ * c / (2 * q) :=
    ⟨(χ * c / (2 * q)) ^ k, Real.rpow_pos_of_pos hbase _, by
      rw [← Real.rpow_mul hbase.le, hk, Real.rpow_one]⟩
  refine ⟨A, hA, ?_⟩
  have hsplit : A ^ m * A ^ (1 - m) = A := by
    rw [← Real.rpow_add hA, add_sub_cancel, Real.rpow_one]
  have hAm : 0 < A ^ m := Real.rpow_pos_of_pos hA _
  calc A * q = A ^ m * (A ^ (1 - m) * q) := by rw [← mul_assoc, hsplit]
    _ = A ^ m * (χ * c / 2) := by
        rw [hA1m]
        field_simp
    _ < A ^ m * (χ * c) :=
        mul_lt_mul_of_pos_left (half_lt_self (mul_pos hχ hc)) hAm
    _ = χ * (A ^ m * c) := by ring
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- With constants that satisfy the smallness conditions, the maximal time is
at most `τ`. -/
theorem lifespan_le {p : CM2Params} {T τ d κ η A k ε : ℝ} {j : ℕ}
    {u v : ℝ → intervalDomainPoint → ℝ} (hχ : 0 < p.χ₀) (hm : p.m < 1)
    (hj : 3 ≤ j) (hjm : 1 ≤ j * p.m)
    (hκ : 0 < κ) (hκv : p.μ * intervalMinimalSignalLower p (stepMass / 2) 3 = 4 * κ)
    (hη : p.ν * η ^ p.γ = 2 * κ)
    (hd0 : 0 < d) (hd4 : d < 1 / 4) (hdκ : p.β * (signalSlope p * d) ^ 2 ≤ κ)
    (hA : 0 < A) (hk : 1 ≤ k) (hkm : k * p.m = k - 1)
    (hAc : A * (k * (4 * k - 1) + p.a) <
      p.χ₀ * (A ^ p.m * ((1 + signalSlope p / p.μ) ^ (-p.β) * κ)))
    (hτ0 : 0 < τ) (hτ1 : (lowerOrderBound p 0 + 1) * τ ≤ 1)
    (hτ2 : p.b * 3 ^ (1 + p.α) * τ ≤ stepMass / 4) (hτ4 : τ < 1 / 2)
    (hε : 0 < ε) (hε1 : 2 * ε < 1) (h2ε : 2 * ε = A * τ ^ k)
    (hsumη : 2 * ε + nearZeroRate p j * τ < η)
    (hsumd : 2 * ε + nearZeroRate p j * τ < A * (d ^ 2) ^ k)
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (htrace : InitialTrace intervalDomainM (stepDatum ε) u) : T ≤ τ := by
  by_contra hcon
  have hτT : τ < T := not_le.mp hcon
  have hd1 : d ≤ 1 := by linarith
  obtain ⟨δ₀, hδ₀, hstart⟩ := exists_start hε hε1 hsol htrace
  have h3 : ∀ t ∈ Ioo 0 τ, ∀ x ∈ Icc (0 : ℝ) 1, intervalDomainLift (u t) x ≤ 3 :=
    fun t ht x hx => (lt_three hχ.le hsol hτT.le
      ⟨δ₀, hδ₀, fun s h0 hδ _ => (hstart s h0 hδ).1⟩ hτ1 t ht x hx).le
  have hmass := half_mass_le (stepDatum_positive hε) hsol htrace hτT.le h3
    stepMass_pos (stepMass_le hε) hτ2
  have hsmall : ∀ t ∈ Ioo 0 τ, ∀ x ∈ Icc 0 d,
      intervalDomainLift (u t) x < 2 * ε + nearZeroRate p j * τ := by
    intro t ht x hx
    have h := lt_near_zero hχ.le hm hj hjm hε hsol hτT.le h3
      ⟨δ₀, hδ₀, fun s h0 hδ _ y hy => by linarith [(hstart s h0 hδ).2 y hy]⟩
      t ht x ⟨hx.1, hx.2.trans hd4.le⟩
    have := mul_lt_mul_of_pos_left ht.2 (nearZeroRate_pos hχ.le j)
    linarith
  obtain ⟨δ₁, hδ₁, hbarrier⟩ :=
    exists_barrier_start hA.le (zero_le_one.trans hk) hε h2ε
  have hdτ : d ^ 2 + τ ≤ 1 := by
    have : d ^ 2 ≤ d * 1 := by
      rw [sq]
      exact mul_le_mul_of_nonneg_left hd1 hd0.le
    linarith
  have hbar := lt_vanishing_barrier hχ.le hsol hτT.le hd0 hd1 hdτ hA hk hkm hAc
    (fun t ht x hx hslope =>
      have htT : t ∈ Ioo 0 T := ⟨ht.1, ht.2.trans hτT⟩
      flux_lower_near_zero hsol htT (h3 t ht)
        (signal_floor_le hsol htT (h3 t ht) (half_pos stepMass_pos).le (hmass t ht))
        hκ hκv hη hd1 hdκ (fun y hy => ((hsmall t ht y hy).trans hsumη).le) hx hslope)
    (fun t ht => (hsmall t ht d (right_mem_Icc.mpr hd0.le)).trans hsumd)
    ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, fun t h0 hδ hτ x hx =>
      ((hstart t h0 (hδ.trans_le (min_le_left _ _))).2 x
        ⟨hx.1, by linarith [hx.2]⟩).trans
        (hbarrier t h0 (hδ.trans_le (min_le_right _ _)) hτ x)⟩
  exact false_of_lt_barrier_at_zero hsol hτ0 hτT (one_pos.trans_le hk)
    (fun t ht => hbar t ht 0 (left_mem_Icc.mpr hd0.le))
end Chemotaxis.SlowChemotaxis
end
end

open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain Chemotaxis.Paper2 Chemotaxis.Paper3 Filter Topology Set
open Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis
open Chemotaxis.SlowChemotaxis
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint

theorem solution (p : CM2Params) (hχ : 0 < p.χ₀)
    (hm : p.m < 1) :
    ∃ u₀ : intervalDomainPoint → ℝ, PaperPositiveInitialDatum intervalDomainM u₀ ∧
      ∃ τ : ℝ, ∀ (T : ℝ) (u v : ℝ → intervalDomainPoint → ℝ),
        IsPaper2ClassicalSolution intervalDomainM p T u v →
        InitialTrace intervalDomainM u₀ u →
        T ≤ τ ∧ ∀ t ∈ Ioo 0 T, ∀ x, u t x < 3 := by
  -- constants that do not depend on the time or the datum
  obtain ⟨j, hj⟩ := exists_nat_ge (max 3 (1 / p.m))
  have hj3 : 3 ≤ j := by exact_mod_cast (le_max_left _ _).trans hj
  have hjm : 1 ≤ j * p.m := (div_le_iff₀ p.hm).mp ((le_max_right _ _).trans hj)
  obtain ⟨κ, hκ, hκv⟩ : ∃ κ > 0,
      p.μ * intervalMinimalSignalLower p (stepMass / 2) 3 = 4 * κ :=
    ⟨p.μ * intervalMinimalSignalLower p (stepMass / 2) 3 / 4,
      div_pos (mul_pos p.hμ (intervalMinimalSignalLower_pos p
        (half_pos stepMass_pos) (by norm_num))) (by norm_num), by ring⟩
  obtain ⟨η, hη0, hη⟩ : ∃ η > 0, p.ν * η ^ p.γ = 2 * κ := by
    have hpos : 0 < 2 * κ / p.ν := div_pos (by linarith) p.hν
    refine ⟨(2 * κ / p.ν) ^ (1 / p.γ), Real.rpow_pos_of_pos hpos _, ?_⟩
    rw [← Real.rpow_mul hpos.le, one_div_mul_cancel p.hγ.ne', Real.rpow_one,
      mul_div_cancel₀ _ p.hν.ne']
  obtain ⟨k, hk0, hkinv⟩ : ∃ k > 0, k * (1 - p.m) = 1 :=
    ⟨1 / (1 - p.m), one_div_pos.mpr (by linarith), one_div_mul_cancel (by linarith)⟩
  have hkm : k * p.m = k - 1 := by linarith
  have hk : 1 ≤ k := by linarith [mul_pos hk0 p.hm]
  -- the radius of the neighbourhood of `0`
  obtain ⟨d, hd0, hdB, -, -, hd4⟩ := exists_small_time
    (K₁ := p.β * signalSlope p ^ 2) (K₂ := 0) (K₃ := 0) hκ one_pos one_pos
    (by norm_num : (0 : ℝ) < 1 / 4)
  have hdκ : p.β * (signalSlope p * d) ^ 2 ≤ κ := by
    have hβ : 0 ≤ p.β * signalSlope p ^ 2 := mul_nonneg p.hβ (sq_nonneg _)
    have hdd : d ^ 2 ≤ d := by
      rw [sq]
      exact mul_le_of_le_one_right hd0.le (by linarith)
    calc p.β * (signalSlope p * d) ^ 2 = p.β * signalSlope p ^ 2 * d ^ 2 := by ring
      _ ≤ p.β * signalSlope p ^ 2 * d := mul_le_mul_of_nonneg_left hdd hβ
      _ ≤ κ := hdB.le
  -- the amplitude of the barrier
  have hV₁ : 0 < 1 + signalSlope p / p.μ := by
    have := div_nonneg (signalSlope_nonneg p) p.hμ.le
    linarith
  obtain ⟨A, hA, hAc⟩ := exists_amplitude (m := p.m)
    (q := k * (4 * k - 1) + p.a) hχ
    (mul_pos (Real.rpow_pos_of_pos hV₁ (-p.β)) hκ)
    (by linarith [mul_pos hk0 (by linarith : 0 < 4 * k - 1), p.ha]) hkinv
  -- the time, and then the datum
  have hL := nearZeroRate_pos (p := p) hχ.le j
  have hlat : 0 < A * (d ^ 2) ^ k :=
    mul_pos hA (Real.rpow_pos_of_pos (pow_pos hd0 2) _)
  obtain ⟨τ, hτ0, hτ1, hτ2, hτ3, hτ4⟩ := exists_small_time
    (K₁ := lowerOrderBound p 0 + 1) (K₂ := p.b * 3 ^ (1 + p.α))
    (K₃ := A + nearZeroRate p j) one_pos (by linarith [stepMass_pos] : 0 < stepMass / 4)
    (lt_min (lt_min hη0 hlat) one_pos) (by norm_num : (0 : ℝ) < 1 / 2)
  have hτk : τ ^ k ≤ τ := by
    calc τ ^ k ≤ τ ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge hτ0 (by linarith) hk
      _ = τ := Real.rpow_one τ
  obtain ⟨ε, hε, h2ε⟩ : ∃ ε > 0, 2 * ε = A * τ ^ k :=
    ⟨A * τ ^ k / 2, half_pos (mul_pos hA (Real.rpow_pos_of_pos hτ0 _)), by ring⟩
  have hsum : 2 * ε + nearZeroRate p j * τ < min (min η (A * (d ^ 2) ^ k)) 1 := by
    have := mul_le_mul_of_nonneg_left hτk hA.le
    linarith
  obtain ⟨hsum', hsum1⟩ := lt_min_iff.mp hsum
  obtain ⟨hsumη, hsumd⟩ := lt_min_iff.mp hsum'
  have hε1 : 2 * ε < 1 := by linarith [mul_pos hL hτ0]
  refine ⟨stepDatum ε, stepDatum_paperPositive hε, τ, fun T u v hsol htrace => ?_⟩
  have hT : T ≤ τ := lifespan_le hχ hm hj3 hjm hκ hκv hη hd0 hd4 hdκ hA hk hkm hAc
    hτ0 hτ1.le hτ2.le hτ4 hε hε1 h2ε hsumη hsumd hsol htrace
  refine ⟨hT, fun t ht x => ?_⟩
  obtain ⟨δ, hδ, hstart⟩ := exists_start hε hε1 hsol htrace
  have hK : 0 ≤ lowerOrderBound p 0 + 1 := by
    linarith [lowerOrderBound_nonneg (p := p) hχ.le le_rfl]
  rw [← lift_coe (u t) x]
  exact lt_three hχ.le hsol le_rfl ⟨δ, hδ, fun s h0 hs _ => (hstart s h0 hs).1⟩
    ((mul_le_mul_of_nonneg_left hT hK).trans hτ1.le) t ht x.1 x.2
