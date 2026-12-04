-- Prove2me | solution 1 for RoughSurfaceScattering.mop_potentials_vanish
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-03T13:59:51.048818+00:00
-- url     : https://prove2.me/submissions/c0471c46-c018-4fd6-916c-b7495f567eef
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic
import Theorems.hex_29.hex_68.Thm_RoughSurfaceScattering_layer_jump_relations
import Theorems.hex_69.hex_cb.Thm_RoughSurfaceScattering_mop_potentials_vanish_strip

open MeasureTheory Filter Topology Set
open RoughSurfaceScattering

lemma mpv_line_cont (s : ℝ) (c : ℝ) : Continuous fun ε : ℝ => (pt s (c + ε) : R2) := by
  have : (fun ε : ℝ => (pt s (c + ε) : R2)) = fun ε => s • pt 1 0 + (c + ε) • pt 0 1 := by
    funext ε; ext i; fin_cases i <;> simp [pt]
  rw [this]; fun_prop

lemma mpv_nebot (f : ℝ → ℝ) (s : ℝ) (S : Set R2) (σ : ℝ)
    (hS : ∀ ε : ℝ, 0 < ε → (pt s (f s + σ * ε) : R2) ∈ S) : (𝓝[S] (gpt f s)).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot]
  have hc : Continuous fun ε : ℝ => (pt s (f s + σ * ε) : R2) := by
    have := (mpv_line_cont s (f s)).comp (continuous_const.mul continuous_id (f := fun ε : ℝ => σ))
    simpa [Function.comp_def] using this
  have ht : Tendsto (fun ε : ℝ => (pt s (f s + σ * ε) : R2)) (𝓝[>] 0) (𝓝 (gpt f s)) := by
    have := hc.tendsto 0
    simp only [mul_zero, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  exact mem_closure_of_tendsto ht (eventually_nhdsWithin_of_forall fun ε hε => hS ε hε)

theorem solution (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (kp km μ : ℝ)
    (hpar : ParamCond kp km μ) (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hm hp : ℝ)
    (hhm : hm < finf f) (hhp : fsup f < hp)
    (φ ψ : ℝ → ℂ) (hφ : IsBC1AlphaGam f α φ) (hψ : IsBC0AlphaGam f α ψ)
    (hzp : ∀ x ∈ Dplus f, doubleLayer f kp hm 1 φ x + singleLayer f kp hm 1 ψ x = 0)
    (hzm : ∀ x ∈ Dminus f, doubleLayer f km hp (-1) φ x + singleLayer f km hp (-1) ψ x = 0) :
    (∀ s, φ s = 0) ∧ ∀ s, ψ s = 0 := by
  set P : R2 → ℂ := fun x => doubleLayer f kp hm 1 φ x + singleLayer f kp hm 1 ψ x with hP
  have hstrip := mop_potentials_vanish_strip f hf kp km μ hpar α hα0 hα1 hm hp hhm hhp φ ψ hφ hψ
    hzp hzm
  have hc0 : Continuous fun x : R2 => x 0 := by fun_prop
  have hc1 : Continuous fun x : R2 => x 1 := by fun_prop
  have hfc : Continuous f := hf.1.continuous
  have hopenP : IsOpen (Dplus f) := isOpen_lt (hfc.comp hc0) hc1
  set Sm : Set R2 := Dminus f ∩ {x | hm < x 1}
  have hopenM : IsOpen Sm := (isOpen_lt hc1 (hfc.comp hc0)).inter (isOpen_lt continuous_const hc1)
  have hPm : ∀ x ∈ Sm, P x = 0 := fun x hx => hstrip x hx.1 hx.2
  -- derivatives vanish on the two open sets
  have hdP : ∀ x ∈ Dplus f, fderiv ℝ P x = 0 := fun x hx => by
    have : P =ᶠ[𝓝 x] fun _ => (0 : ℂ) := by
      filter_upwards [hopenP.mem_nhds hx] with y hy using hzp y hy
    rw [this.fderiv_eq]; simp
  have hdM : ∀ x ∈ Sm, fderiv ℝ P x = 0 := fun x hx => by
    have : P =ᶠ[𝓝 x] fun _ => (0 : ℂ) := by
      filter_upwards [hopenM.mem_nhds hx] with y hy using hPm y hy
    rw [this.fderiv_eq]; simp
  have hfinf : ∀ s, finf f ≤ f s := by
    obtain ⟨Cf, hCf⟩ := hf.2.2.1
    have hbdd : BddBelow (range f) := ⟨-Cf, by rintro _ ⟨t, rfl⟩; exact (abs_le.mp (hCf t)).1⟩
    exact fun s => ciInf_le hbdd s
  have key : ∀ s, φ s = 0 ∧ ψ s = 0 := by
    intro s
    have hg0 : (gpt f s : R2) 0 = s := by simp [gpt, pt]
    have hg1 : (gpt f s : R2) 1 = f s := by simp [gpt, pt]
    haveI hneP : (𝓝[Dplus f] (gpt f s)).NeBot := mpv_nebot f s _ 1 fun ε hε => by
      show f ((pt s (f s + 1 * ε) : R2) 0) < (pt s (f s + 1 * ε) : R2) 1
      simp [pt]; linarith
    haveI hneM : (𝓝[Dminus f] (gpt f s)).NeBot := mpv_nebot f s _ (-1) fun ε hε => by
      show (pt s (f s + -1 * ε) : R2) 1 < f ((pt s (f s + -1 * ε) : R2) 0)
      simp [pt]; linarith
    have hSm_ev : ∀ᶠ x in 𝓝[Dminus f] (gpt f s), x ∈ Sm := by
      have hU : {x : R2 | hm < x 1} ∈ 𝓝 (gpt f s) := by
        refine (isOpen_lt continuous_const hc1).mem_nhds ?_
        show hm < (gpt f s : R2) 1
        rw [hg1]; linarith [hfinf s]
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hU] with x hx1 hx2
      exact ⟨hx1, hx2⟩
    obtain ⟨⟨c, d, hc, hd, hcd⟩, ⟨c', d', hc', hd', hcd'⟩⟩ :=
      layer_jump_relations f hf kp hpar.1 α hα0 hα1 hm hhm φ ψ hφ hψ s
    have hc0' : c = 0 := tendsto_nhds_unique hc
      (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun x hx => (hzp x hx).symm))
    have hd0' : d = 0 := tendsto_nhds_unique hd
      (tendsto_const_nhds.congr' (hSm_ev.mono fun x hx => (hPm x hx).symm))
    have hc'0 : c' = 0 := tendsto_nhds_unique hc'
      (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun x hx => by
        show (0 : ℂ) = fderiv ℝ P x (normalUp f s); rw [hdP x hx]; rfl))
    have hd'0 : d' = 0 := tendsto_nhds_unique hd'
      (tendsto_const_nhds.congr' (hSm_ev.mono fun x hx => by
        show (0 : ℂ) = fderiv ℝ P x (normalUp f s); rw [hdM x hx]; rfl))
    refine ⟨?_, ?_⟩
    · rw [← hcd, hc0', hd0', sub_zero]
    · have := hcd'; rw [hc'0, hd'0, sub_zero] at this
      exact neg_eq_zero.mp this.symm
  exact ⟨fun s => (key s).1, fun s => (key s).2⟩
