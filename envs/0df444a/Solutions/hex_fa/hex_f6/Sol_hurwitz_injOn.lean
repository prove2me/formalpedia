-- Prove2me | solution 1 for hurwitz_injOn
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:55:39.201494+00:00
-- url     : https://prove2.me/submissions/7ece316d-6df4-45e8-9212-2b956a67cfd4

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_23.hex_01.Thm_hurwitz_ne_zero

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex Metric Filter Topology Set
theorem _root_.solution {ι : Type*} {l : Filter ι} [l.NeBot] {F : ι → ℂ → ℂ} {f : ℂ → ℂ}
    {U : Set ℂ} (hU : IsOpen U) (hUc : IsPreconnected U)
    (hF : ∀ i, DifferentiableOn ℂ (F i) U) (hinj : ∀ i, InjOn (F i) U)
    (hconv : TendstoLocallyUniformlyOn F f l U) {z0 : ℂ} (hz0 : z0 ∈ U)
    (hd : deriv f z0 ≠ 0) : InjOn f U := by
  intro a ha b hb hab
  by_contra hne
  have hfd : DifferentiableOn ℂ f U :=
    hconv.differentiableOn (Eventually.of_forall hF) hU
  have han : AnalyticOnNhd ℂ f U := hfd.analyticOnNhd hU
  set g : ℂ → ℂ := fun z => f z - f b with hg
  have hgan : AnalyticOnNhd ℂ g U := fun z hz => (han z hz).sub analyticAt_const
  have hnz : ¬ ∀ᶠ z in 𝓝 a, g z = 0 := by
    intro hev
    have hEq : EqOn g 0 U := hgan.eqOn_zero_of_preconnected_of_eventuallyEq_zero hUc ha hev
    have hloc : f =ᶠ[𝓝 z0] fun _ => f b := by
      filter_upwards [hU.mem_nhds hz0] with z hz
      have := hEq hz
      simp only [hg, Pi.zero_apply, sub_eq_zero] at this
      exact this
    apply hd
    rw [hloc.deriv_eq]
    simp
  have hev : ∀ᶠ z in 𝓝[≠] a, g z ≠ 0 :=
    ((hgan a ha).eventually_eq_zero_or_eventually_ne_zero).resolve_left hnz
  rw [eventually_nhdsWithin_iff] at hev
  have hbU : ({b}ᶜ : Set ℂ) ∈ 𝓝 a := isOpen_compl_singleton.mem_nhds hne
  obtain ⟨ε, hε, hεsub⟩ := Metric.mem_nhds_iff.1
    (inter_mem (inter_mem hev (hU.mem_nhds ha)) hbU)
  set r := ε / 2 with hr
  have hr0 : 0 < r := by positivity
  have hcb : closedBall a r ⊆ ball a ε := closedBall_subset_ball (by rw [hr]; linarith)
  have hcbU : closedBall a r ⊆ U := fun z hz => (hεsub (hcb hz)).1.2
  have hcbb : ∀ z ∈ closedBall a r, z ≠ b := fun z hz => (hεsub (hcb hz)).2
  have hcbg : ∀ z ∈ closedBall a r, z ≠ a → g z ≠ 0 := fun z hz => (hεsub (hcb hz)).1.1
  have hunif : TendstoUniformlyOn F f l (closedBall a r) :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).1 hconv _ hcbU (isCompact_closedBall a r)
  have hptb : Tendsto (fun i => F i b) l (𝓝 (f b)) := hconv.tendsto_at hb
  have hconv' : TendstoUniformlyOn (fun i z => F i z - F i b) g l (closedBall a r) :=
    hunif.sub (hptb.tendstoUniformlyOn_const _)
  have key := hurwitz_ne_zero hr0 (F := fun i z => F i z - F i b) (g := g)
    (fun i => ((hF i).mono hcbU).sub_const _)
    (fun i z hz h => hcbb z hz (hinj i (hcbU hz) hb (sub_eq_zero.1 h)))
    hconv' ((hfd.mono hcbU).continuousOn.sub continuousOn_const |>.mono
      sphere_subset_closedBall)
    (fun z hz => hcbg z (sphere_subset_closedBall hz) (by
      rintro rfl
      rw [mem_sphere, dist_self] at hz
      exact hr0.ne hz))
  exact key (by simp [hg, hab])
