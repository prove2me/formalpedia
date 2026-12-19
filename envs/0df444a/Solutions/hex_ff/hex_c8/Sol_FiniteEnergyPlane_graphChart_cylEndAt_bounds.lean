-- Prove2me | solution 1 for FiniteEnergyPlane.graphChart_cylEndAt_bounds
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-18T19:45:12.945108+00:00
-- url     : https://prove2.me/submissions/4f9f1bcd-c515-4fd8-a7f2-40ecd79e20b8

import Definitions.hex_be.hex_c3.Def_FiniteEnergyPlane_GraphChart
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Theorems.hex_37.hex_c1.Thm_FiniteEnergyPlane_contDiffAt_aCoord_proj
import Theorems.hex_27.hex_c9.Thm_FiniteEnergyPlane_isCompact_energySurface
import Theorems.hex_c9.hex_27.Thm_FiniteEnergyPlane_proj_mem_energySurface
import Theorems.hex_8f.hex_cd.Thm_FiniteEnergyPlane_exists_norm_fderiv_symplCoord_mul_norm_le
import Theorems.hex_3b.hex_02.Thm_FiniteEnergyPlane_exists_norm_iteratedFDeriv_exp_smul_le



/-! # B c3d280b4 / HC, layer A: plumbing. -/

namespace FiniteEnergyPlane

open Filter Topology Metric Set
open scoped ContDiff Nat Real

noncomputable section

namespace KBC

lemma scaleToS_pos' (H : V 1 → ℝ) (y : V 1) : 0 < scaleToS H y := by
  unfold scaleToS; split_ifs with h
  · exact (Classical.choose_spec h).1
  · exact one_pos

/-- `y = e^{2a} x` for `(a, x) = symplCoord H y`, for every `y`. -/
lemma exp_smul_symplCoord (H : V 1 → ℝ) (y : V 1) :
    Real.exp (2 * (symplCoord H y).1) • (symplCoord H y).2 = y := by
  have hr := scaleToS_pos' H y
  simp only [symplCoord, aCoord, proj]
  rw [show 2 * (-Real.log (scaleToS H y) / 2) = -Real.log (scaleToS H y) by ring,
    Real.exp_neg, Real.exp_log hr, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]

/-- Faà di Bruno bound on open sets, in terms of global iterated derivatives. -/
lemma fdb {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : F → G} {X : E → F} {U : Set E} {V : Set F} (hU : IsOpen U) (hV : IsOpen V)
    (hf : ContDiffOn ℝ ∞ f V) (hX : ContDiffOn ℝ ∞ X U) (hmaps : MapsTo X U V) {q : E}
    (hq : q ∈ U) {k : ℕ} {C D : ℝ} (hC : ∀ i ≤ k, ‖iteratedFDeriv ℝ i f (X q)‖ ≤ C)
    (hD : ∀ i, 1 ≤ i → i ≤ k → ‖iteratedFDeriv ℝ i X q‖ ≤ D ^ i) :
    ‖iteratedFDeriv ℝ k (fun y => f (X y)) q‖ ≤ k ! * C * D ^ k := by
  have key := norm_iteratedFDerivWithin_comp_le (𝕜 := ℝ) (n := k) (N := ∞) hf hX
    (by exact_mod_cast le_top) hV.uniqueDiffOn hU.uniqueDiffOn hmaps hq (C := C) (D := D)
    (fun i hi => by rw [iteratedFDerivWithin_of_isOpen i hV (hmaps hq)]; exact hC i hi)
    (fun i hi1 hi => by rw [iteratedFDerivWithin_of_isOpen i hU hq]; exact hD i hi1 hi)
  rwa [iteratedFDerivWithin_of_isOpen k hU hq] at key

/-- If `f (x + v) = f x + w` near nothing special, the positive-order derivatives are
`v`-invariant. -/
lemma iteratedFDeriv_succ_add_eq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {v : E} {w : F}
    (h : ∀ x, f (x + v) = f x + w) {x : E} (hf : ContDiffAt ℝ ∞ f x) (i : ℕ) :
    iteratedFDeriv ℝ (i + 1) f (x + v) = iteratedFDeriv ℝ (i + 1) f x := by
  rw [← iteratedFDeriv_comp_add_right, show (fun z => f (z + v)) = f + fun _ => w from
    funext fun z => h z, iteratedFDeriv_add_apply (hf.of_le (by exact_mod_cast le_top))
    contDiffAt_const, iteratedFDeriv_const_of_ne (by omega), Pi.zero_apply, add_zero]

/-- A function continuous on `Icc a b × ℝ × closedBall 0 r`, `1`-periodic in the middle variable,
is bounded there. -/
lemma exists_bound_periodic {X : Type*} [NormedAddCommGroup X] (g : ℝ × ℝ × ℂ → X)
    (a b r : ℝ) (hg : ContinuousOn g (Icc a b ×ˢ Icc 0 1 ×ˢ closedBall 0 r))
    (hper : ∀ s t z, g (s, t + 1, z) = g (s, t, z)) :
    ∃ K, ∀ s ∈ Icc a b, ∀ t : ℝ, ∀ z ∈ closedBall (0 : ℂ) r, ‖g (s, t, z)‖ ≤ K := by
  have hK : IsCompact (Icc a b ×ˢ Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) r) :=
    isCompact_Icc.prod (isCompact_Icc.prod (isCompact_closedBall _ _))
  obtain ⟨K, hK⟩ := (hK.image_of_continuousOn (hg.norm)).bddAbove
  refine ⟨K, fun s hs t z hz => ?_⟩
  have hp : Function.Periodic (fun t => g (s, t, z)) 1 := fun t => hper s t z
  obtain ⟨y, hy, hyt⟩ := hp.exists_mem_Ico₀ one_pos t
  rw [show g (s, t, z) = g (s, y, z) from hyt]
  exact hK ⟨(s, y, z), ⟨hs, Ico_subset_Icc_self hy, hz⟩, rfl⟩

end KBC

end

end FiniteEnergyPlane

/-! # HC, layer B: `symplCoord` and `(a, x) ↦ e^{2a} x` (wrappers of published bounds). -/

namespace FiniteEnergyPlane

open Filter Topology Metric Set
open scoped ContDiff Nat Real

noncomputable section

namespace KBC

variable (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
include hH

lemma contDiffAt_symplCoord {y : V 1} (hy : y ≠ 0) : ContDiffAt ℝ ∞ (symplCoord H) y := by
  obtain ⟨h1, h2⟩ := contDiffAt_aCoord_proj H hH y hy
  exact h1.prodMk h2

lemma exists_norm_fderiv_symplCoord_mul_le :
    ∃ K, ∀ y : V 1, y ≠ 0 → ‖fderiv ℝ (symplCoord H) y‖ * ‖y‖ ≤ K :=
  exists_norm_fderiv_symplCoord_mul_norm_le H hH

/-- Points of `S` have norm bounded above and below. -/
lemma exists_norm_bounds_energySurface :
    ∃ m > 0, ∃ M, ∀ x ∈ energySurface H, m ≤ ‖x‖ ∧ ‖x‖ ≤ M := by
  have hc := isCompact_energySurface H hH
  have h0 : (0 : V 1) ∉ energySurface H := by
    intro h
    have := hH.2.2 0 h
    simp at this
  obtain ⟨m, hm, hball⟩ := Metric.isOpen_iff.1 hc.isClosed.isOpen_compl 0 h0
  obtain ⟨M, hM⟩ := hc.isBounded.exists_norm_le
  refine ⟨m, hm, M, fun x hx => ⟨?_, hM x hx⟩⟩
  by_contra hlt
  push Not at hlt
  exact hball (by simpa using hlt) hx

end KBC

namespace KBC

/-- The map `(a, x) ↦ e^{2a} x`. -/
def expSmul (p : ℝ × V 1) : V 1 := Real.exp (2 * p.1) • p.2

lemma contDiff_expSmul : ContDiff ℝ ∞ expSmul :=
  ((ContDiff.comp Real.contDiff_exp (contDiff_const.mul contDiff_fst)).smul contDiff_snd)

lemma exists_bound_iteratedFDeriv_expSmul (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (i : ℕ) : ∃ K, ∀ a : ℝ, ∀ x ∈ energySurface H,
      ‖iteratedFDeriv ℝ i expSmul (a, x)‖ ≤ K * Real.exp (2 * a) :=
  exists_norm_iteratedFDeriv_exp_smul_le H hH i

lemma expSmul_symplCoord (H : V 1 → ℝ) (y : V 1) : expSmul (symplCoord H y) = y :=
  exp_smul_symplCoord H y

end KBC

end

end FiniteEnergyPlane

/-! # HC, layer C: cylinder coordinates and the asymptotic model. -/

namespace FiniteEnergyPlane

open Filter Topology Metric Set
open scoped ContDiff Nat Real

noncomputable section

namespace KBC

lemma cylEndAt_add_one (w₀ : ℂ) (s t : ℝ) : cylEndAt w₀ s (t + 1) = cylEndAt w₀ s t := by
  simp only [cylEndAt, cwLoop]
  congr 2
  rw [show (-(2 * π * (t + 1) : ℝ) : ℂ) * Complex.I =
      (-(2 * π * t : ℝ) : ℂ) * Complex.I - 2 * π * Complex.I by push_cast; ring,
    Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]

lemma norm_cylEndAt_sub (w₀ : ℂ) (s t : ℝ) :
    ‖cylEndAt w₀ s t - w₀‖ = Real.exp (-(2 * π * s)) := by
  simp only [cylEndAt, cwLoop, add_sub_cancel_left, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  rw [show (-(2 * π * t : ℝ) : ℂ) * Complex.I = ((-(2 * π * t) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one]

lemma contDiff_cylMap (w₀ : ℂ) :
    ContDiff ℝ ∞ (fun q : ℝ × ℝ × ℂ => (cylEndAt w₀ q.1 q.2.1, q.2.2)) := by
  have hr : ContDiff ℝ ∞ (fun x : ℝ => (x : ℂ)) := Complex.ofRealCLM.contDiff
  unfold cylEndAt cwLoop
  fun_prop

/-- The asymptotic model `(s, t, b) ↦ (-T s, 0) + Ψ₀ (t, b)`. -/
def model (T : ℝ) (Ψ₀ : ℝ × ℂ → ℝ × V 1) (q : ℝ × ℝ × ℂ) : ℝ × V 1 :=
  ((-(T * q.1), (0 : V 1)) + Ψ₀ (q.2.1, q.2.2) : ℝ × V 1)

section model

variable {T : ℝ} {Ψ₀ : ℝ × ℂ → ℝ × V 1} (hΨ : ContDiff ℝ ∞ Ψ₀)
  (hper : ∀ t : ℝ, ∀ b : ℂ, Ψ₀ (t + 1, b) = Ψ₀ (t, b))
include hΨ

lemma contDiff_model : ContDiff ℝ ∞ (model T Ψ₀) := by
  unfold model
  exact (contDiff_const.mul contDiff_fst).neg.prodMk contDiff_const |>.add
    (hΨ.comp (contDiff_fst.comp contDiff_snd |>.prodMk (contDiff_snd.comp contDiff_snd)))

include hper

lemma model_shift (q : ℝ × ℝ × ℂ) (σ : ℝ) (m : ℕ) :
    model T Ψ₀ (q + (σ, (m : ℝ), 0)) = model T Ψ₀ q + (-(T * σ), 0) := by
  have hm : ∀ t b, Ψ₀ (t + m, b) = Ψ₀ (t, b) := by
    intro t b
    induction m with
    | zero => simp
    | succ k ih => push_cast; rw [← add_assoc, hper, ih]
  obtain ⟨s, t, b⟩ := q
  simp only [model, Prod.mk_add_mk, add_zero, hm]
  ext <;> simp <;> ring

lemma iteratedFDeriv_model_eq (i : ℕ) (s t : ℝ) (b : ℂ) :
    iteratedFDeriv ℝ (i + 1) (model T Ψ₀) (s, t, b) =
      iteratedFDeriv ℝ (i + 1) (model T Ψ₀) (0, t, b) := by
  have := iteratedFDeriv_succ_add_eq (f := model T Ψ₀) (v := ((s, (0 : ℕ), 0) : ℝ × ℝ × ℂ))
    (fun x => by simpa using model_shift (T := T) hΨ hper x s 0) ((contDiff_model (T := T) hΨ).contDiffAt) i
    (x := (0, t, b))
  simpa using this

lemma exists_bound_iteratedFDeriv_model (c : ℝ) (i : ℕ) :
    ∃ K, ∀ s t : ℝ, ∀ b ∈ closedBall (0 : ℂ) c,
      ‖iteratedFDeriv ℝ (i + 1) (model T Ψ₀) (s, t, b)‖ ≤ K := by
  have hcont := (contDiff_model (T := T) hΨ).continuous_iteratedFDeriv (m := i + 1)
    (by exact_mod_cast le_top)
  obtain ⟨K, hK⟩ := exists_bound_periodic (fun q => iteratedFDeriv ℝ (i + 1) (model T Ψ₀) q)
    0 0 c hcont.continuousOn (fun s t z => by
      have := iteratedFDeriv_succ_add_eq (f := model T Ψ₀) (v := ((0, (1 : ℕ), 0) : ℝ × ℝ × ℂ))
        (fun x => by simpa using model_shift (T := T) hΨ hper x 0 1) ((contDiff_model (T := T) hΨ).contDiffAt) i
        (x := (s, t, z))
      simpa using this)
  exact ⟨K, fun s t b hb => by
    rw [iteratedFDeriv_model_eq (T := T) hΨ hper]; exact hK 0 ⟨le_rfl, le_rfl⟩ t b hb⟩

lemma fderiv_model_eq (s t : ℝ) (b : ℂ) :
    fderiv ℝ (model T Ψ₀) (s, t, b) = fderiv ℝ (model T Ψ₀) (0, t, b) := by
  have := fderiv_comp_add_right (𝕜 := ℝ) (f := model T Ψ₀) (x := ((0, t, b) : ℝ × ℝ × ℂ))
    ((s, 0, 0) : ℝ × ℝ × ℂ)
  rw [show (fun x => model T Ψ₀ (x + ((s, 0, 0) : ℝ × ℝ × ℂ))) =
    fun x => model T Ψ₀ x + (-(T * s), 0) from funext fun x => by
      simpa using model_shift (T := T) hΨ hper x s 0, fderiv_add_const] at this
  simpa using this.symm

/-- Uniform injectivity of the model derivative. -/
lemma exists_uniform_injective_model (c : ℝ) (hc : 0 ≤ c)
    (hinj : ∀ t : ℝ, ∀ b ∈ closedBall (0 : ℂ) c,
      Function.Injective (fderiv ℝ (model T Ψ₀) (0, t, b))) :
    ∃ κ > 0, ∀ s t : ℝ, ∀ b ∈ closedBall (0 : ℂ) c, ∀ v : ℝ × ℝ × ℂ,
      κ * ‖v‖ ≤ ‖fderiv ℝ (model T Ψ₀) (s, t, b) v‖ := by
  have hD := (contDiff_model (T := T) hΨ).continuous_fderiv (by simp)
  set Kset : Set (ℝ × ℂ × (ℝ × ℝ × ℂ)) := Icc 0 1 ×ˢ closedBall 0 c ×ˢ sphere 0 1
  have hK : IsCompact Kset := isCompact_Icc.prod ((isCompact_closedBall _ _).prod
    (isCompact_sphere _ _))
  have hne : Kset.Nonempty := by
    refine ⟨(0, 0, (1, 0, 0)), ⟨by simp, by simp [hc], by simp⟩⟩
  have hf : Continuous fun p : ℝ × ℂ × (ℝ × ℝ × ℂ) =>
      ‖fderiv ℝ (model T Ψ₀) (0, p.1, p.2.1) p.2.2‖ :=
    ((hD.comp (continuous_const.prodMk (continuous_fst.prodMk
      (continuous_fst.comp continuous_snd)))).clm_apply (continuous_snd.comp continuous_snd)).norm
  obtain ⟨p, hp, hmin⟩ := hK.exists_isMinOn hne hf.continuousOn
  refine ⟨‖fderiv ℝ (model T Ψ₀) (0, p.1, p.2.1) p.2.2‖, ?_, fun s t b hb v => ?_⟩
  · show 0 < _
    rw [norm_pos_iff]
    intro h0
    have hv : p.2.2 ≠ 0 := ne_of_mem_sphere hp.2.2 one_ne_zero
    exact hv ((hinj p.1 p.2.1 hp.2.1) (by rw [h0, map_zero]))
  · rw [fderiv_model_eq (T := T) hΨ hper s t b]
    have hpt : Function.Periodic (fun t => fderiv ℝ (model T Ψ₀) (0, t, b)) 1 := fun t => by
      have := fderiv_comp_add_right (𝕜 := ℝ) (f := model T Ψ₀) (x := ((0, t, b) : ℝ × ℝ × ℂ))
        ((0, 1, 0) : ℝ × ℝ × ℂ)
      rw [show (fun x => model T Ψ₀ (x + ((0, 1, 0) : ℝ × ℝ × ℂ))) =
        fun x => model T Ψ₀ x + (-(T * 0), 0) from funext fun x => by
          simpa using model_shift (T := T) hΨ hper x 0 1, fderiv_add_const] at this
      simpa using this.symm
    obtain ⟨y, hy, hyt⟩ := hpt.exists_mem_Ico₀ one_pos t
    rw [show fderiv ℝ (model T Ψ₀) (0, t, b) = fderiv ℝ (model T Ψ₀) (0, y, b) from hyt]
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    have hn : 0 < ‖v‖ := norm_pos_iff.2 hv
    have hmem : ((y, b, ‖v‖⁻¹ • v) : ℝ × ℂ × (ℝ × ℝ × ℂ)) ∈ Kset :=
      ⟨Ico_subset_Icc_self hy, hb, by simp [norm_smul, inv_mul_cancel₀ hn.ne']⟩
    have := hmin hmem
    simp only [mem_setOf_eq, map_smul, norm_smul, norm_inv, norm_norm] at this
    calc _ * ‖v‖ ≤ (‖v‖⁻¹ * ‖fderiv ℝ (model T Ψ₀) (0, y, b) v‖) * ‖v‖ :=
          mul_le_mul_of_nonneg_right this hn.le
      _ = _ := by field_simp

end model

end KBC

end

end FiniteEnergyPlane

/-! # HC `graphChart_cylEndAt_bounds` ffc8be38: main assembly. -/

namespace FiniteEnergyPlane

open Filter Topology Metric Set
open scoped ContDiff Nat Real

noncomputable section

namespace KBC

theorem hc_main (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (Γ₀ : Finset ℂ) (u₀ : ℂ → V 1)
    (hΓ : (Γ₀ : Set ℂ) ⊆ ball 0 1) (c : ℝ) (Φ : ℂ × ℂ → V 1)
    (hΦ : IsGraphChart H e ρ Γ₀ u₀ c Φ) (w₀ : ℂ) (hw₀ : w₀ ∈ Γ₀) :
    ∃ S : ℝ, ∃ r > 0, ∀ n : ℕ, ∃ C : ℝ, ∀ s ≥ S, ∀ t : ℝ, ∀ b ∈ ball (0 : ℂ) r,
      cylEndAt w₀ s t ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ) ∧
      Φ (cylEndAt w₀ s t, b) ≠ 0 ∧
      ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × ℂ => Φ (cylEndAt w₀ q.1 q.2.1, q.2.2)) (s, t, b) ∧
      (∀ k ≤ n, ‖iteratedFDeriv ℝ k (fun q : ℝ × ℝ × ℂ => Φ (cylEndAt w₀ q.1 q.2.1, q.2.2))
        (s, t, b)‖ ≤ C * ‖Φ (cylEndAt w₀ s t, 0)‖) ∧
      ‖Φ (cylEndAt w₀ s t, 0)‖ ≤ C * ‖Φ (cylEndAt w₀ s t, b)‖ ∧
      ∀ v : ℝ × ℝ × ℂ, ‖Φ (cylEndAt w₀ s t, 0)‖ * ‖v‖ ≤
        C * ‖fderiv ℝ (fun q : ℝ × ℝ × ℂ => Φ (cylEndAt w₀ q.1 q.2.1, q.2.2)) (s, t, b) v‖ := by
  obtain ⟨hc, R, hR1, hsm, hnz, -, -, hend⟩ := hΦ
  obtain ⟨T, Ψ₀, -, hΨ, hper, hinj, hconv⟩ := hend w₀ hw₀
  set F : ℝ × ℝ × ℂ → V 1 := fun q => Φ (cylEndAt w₀ q.1 q.2.1, q.2.2) with hFdef
  set G : ℝ × ℝ × ℂ → ℝ × V 1 := fun q => symplCoord H (F q) with hGdef
  set M := model T Ψ₀ with hMdef
  have hMs : ContDiff ℝ ∞ M := contDiff_model (T := T) hΨ
  have hinj' : ∀ t : ℝ, ∀ b ∈ closedBall (0 : ℂ) c, Function.Injective (fderiv ℝ M (0, t, b)) :=
    hinj
  have hconv' : ∀ k : ℕ, ∀ ε > (0 : ℝ), ∃ S : ℝ, ∀ s ≥ S, ∀ t : ℝ, ∀ b ∈ ball (0 : ℂ) c,
      ‖iteratedFDeriv ℝ k (fun q => G q - M q) (s, t, b)‖ < ε := hconv
  -- geometry near `w₀`
  have hopen : IsOpen (ball (0 : ℂ) 1 ∩ ((Γ₀.erase w₀ : Finset ℂ) : Set ℂ)ᶜ) :=
    isOpen_ball.inter (Γ₀.erase w₀).finite_toSet.isClosed.isOpen_compl
  have hw₀O : w₀ ∈ ball (0 : ℂ) 1 ∩ ((Γ₀.erase w₀ : Finset ℂ) : Set ℂ)ᶜ :=
    ⟨hΓ (Finset.mem_coe.2 hw₀), by simp⟩
  obtain ⟨δ, hδ, hδO⟩ := Metric.isOpen_iff.1 hopen w₀ hw₀O
  have hgeom : ∀ z : ℂ, 0 < ‖z - w₀‖ → ‖z - w₀‖ < δ → z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ) := by
    intro z h0 hz
    have hzO := hδO (by rwa [mem_ball, dist_eq_norm])
    refine ⟨hzO.1, fun hzΓ => hzO.2 ?_⟩
    have hne : z ≠ w₀ := by intro h; simp [h] at h0
    simp only [Finset.coe_erase, mem_diff, Finset.mem_coe, mem_singleton_iff]
    exact ⟨hzΓ, hne⟩
  set S₀ : ℝ := -Real.log δ / (2 * π) + 1 / 2 with hS₀
  have hcyl : ∀ s, S₀ < s → ∀ t, cylEndAt w₀ s t ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ) := by
    intro s hs t
    apply hgeom
    · rw [norm_cylEndAt_sub]; exact Real.exp_pos _
    · rw [norm_cylEndAt_sub]
      have hpi := Real.pi_pos
      have h1 : 2 * π * S₀ = -Real.log δ + π := by rw [hS₀]; field_simp
      have h2 : 2 * π * S₀ < 2 * π * s := mul_lt_mul_of_pos_left hs (by positivity)
      calc Real.exp (-(2 * π * s)) < Real.exp (Real.log δ) := Real.exp_lt_exp.2 (by linarith)
        _ = δ := Real.exp_log hδ
  set U : Set (ℝ × ℝ × ℂ) := {q | S₀ < q.1} ∩ {q | q.2.2 ∈ ball (0 : ℂ) c} with hUdef
  have hUo : IsOpen U :=
    (isOpen_lt continuous_const continuous_fst).inter
      (isOpen_ball.preimage (continuous_snd.comp continuous_snd))
  have hD : IsOpen ((ball (0 : ℂ) R \ (Γ₀ : Set ℂ)) ×ˢ ball (0 : ℂ) c) :=
    (isOpen_ball.sdiff Γ₀.finite_toSet.isClosed).prod isOpen_ball
  have hFU : ∀ q ∈ U, ContDiffAt ℝ ∞ F q ∧ F q ≠ 0 := by
    intro q hq
    have hz := hcyl q.1 hq.1 q.2.1
    have hmem : (cylEndAt w₀ q.1 q.2.1, q.2.2) ∈ (ball (0 : ℂ) R \ (Γ₀ : Set ℂ)) ×ˢ ball 0 c :=
      ⟨⟨ball_subset_ball hR1.le hz.1, hz.2⟩, hq.2⟩
    exact ⟨(hsm.contDiffAt (hD.mem_nhds hmem)).comp q (contDiff_cylMap w₀).contDiffAt,
      (hnz _ hmem.1 _ hmem.2).1⟩
  have hGU : ∀ q ∈ U, ContDiffAt ℝ ∞ G q := fun q hq =>
    (contDiffAt_symplCoord H hH (hFU q hq).2).comp q (hFU q hq).1
  have hFG : (fun y => expSmul (G y)) = F := funext fun y => expSmul_symplCoord H (F y)
  have hGper : ∀ (i : ℕ) (s t : ℝ) (z : ℂ),
      iteratedFDeriv ℝ i G (s, t + 1, z) = iteratedFDeriv ℝ i G (s, t, z) := by
    intro i s t z
    have h1 : ((s, t + 1, z) : ℝ × ℝ × ℂ) = (s, t, z) + (0, 1, 0) := by simp
    rw [h1, ← iteratedFDeriv_comp_add_right]
    congr 1
    funext q
    simp [hGdef, hFdef, cylEndAt_add_one]
  -- constants independent of `n`
  obtain ⟨κ, hκ, hκM⟩ := exists_uniform_injective_model (T := T) hΨ hper c hc.le hinj'
  obtain ⟨Kσ, hKσ⟩ := exists_norm_fderiv_symplCoord_mul_le H hH
  obtain ⟨m, hm, Mx, hmM⟩ := exists_norm_bounds_energySurface H hH
  obtain ⟨KΨ, hKΨ⟩ := exists_bound_periodic (fun q => Ψ₀ (q.2.1, q.2.2)) 0 0 c
    (hΨ.continuous.comp ((continuous_fst.comp continuous_snd).prodMk
      (continuous_snd.comp continuous_snd))).continuousOn (fun s t z => by simp [hper])
  obtain ⟨S0c, hS0c⟩ := hconv' 0 1 one_pos
  obtain ⟨S1c, hS1c⟩ := hconv' 1 (κ / 2) (half_pos hκ)
  choose Sf hSf using fun i => hconv' i 1 one_pos
  choose KM hKM using fun j => exists_bound_iteratedFDeriv_model (T := T) hΨ hper c j
  choose KP hKP using fun i => exists_bound_iteratedFDeriv_expSmul H hH i
  set S : ℝ := max (S₀ + 1) (max 0 (max S0c S1c)) with hSdef
  have hSS₀ : S₀ < S := by have := le_max_left (S₀ + 1) (max 0 (max S0c S1c)); linarith
  have hS0 : 0 ≤ S := (le_max_left _ _).trans (le_max_right _ _)
  have hSc0 : S0c ≤ S := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hSc1 : S1c ≤ S := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  set Cr : ℝ := |Mx| / m * Real.exp (4 * KΨ + 4) with hCr
  have hCr0 : 0 ≤ Cr := by positivity
  -- pointwise facts for `s ≥ S`, `b ∈ ball 0 c`
  have hmemU : ∀ s ≥ S, ∀ t : ℝ, ∀ b ∈ ball (0 : ℂ) c, ((s, t, b) : ℝ × ℝ × ℂ) ∈ U :=
    fun s hs t b hb => ⟨by simp only [mem_setOf_eq]; linarith, hb⟩
  have hnormF : ∀ q ∈ U, ‖F q‖ = Real.exp (2 * (G q).1) * ‖(G q).2‖ ∧
      (G q).2 ∈ energySurface H := by
    intro q hq
    refine ⟨?_, proj_mem_energySurface H hH _ (hFU q hq).2⟩
    conv_lhs => rw [← expSmul_symplCoord H (F q)]
    simp only [expSmul, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    rfl
  have ha : ∀ s ≥ S, ∀ t : ℝ, ∀ b ∈ ball (0 : ℂ) c,
      |(G (s, t, b)).1 - (-(T * s))| ≤ KΨ + 1 := by
    intro s hs t b hb
    have h := hS0c s (hSc0.trans hs) t b hb
    rw [norm_iteratedFDeriv_zero] at h
    have h1 : |(G (s, t, b)).1 - (M (s, t, b)).1| < 1 := by
      have := (norm_fst_le (G (s, t, b) - M (s, t, b))).trans_lt h
      simpa [Real.norm_eq_abs] using this
    have h2 : |(Ψ₀ (t, b)).1| ≤ KΨ := by
      have := hKΨ 0 ⟨le_rfl, le_rfl⟩ t b (ball_subset_closedBall hb)
      exact (by simpa [Real.norm_eq_abs] using (norm_fst_le (Ψ₀ (t, b))).trans this)
    have hM1 : (M (s, t, b)).1 = -(T * s) + (Ψ₀ (t, b)).1 := by simp [hMdef, model]
    rw [hM1] at h1
    calc |(G (s, t, b)).1 - -(T * s)| = |((G (s, t, b)).1 - (-(T * s) + (Ψ₀ (t, b)).1)) +
          (Ψ₀ (t, b)).1| := by ring_nf
      _ ≤ _ := (abs_add_le _ _).trans (by linarith)
  have hexpF : ∀ s ≥ S, ∀ t : ℝ, ∀ b ∈ ball (0 : ℂ) c,
      Real.exp (2 * (G (s, t, b)).1) * m ≤ ‖F (s, t, b)‖ := by
    intro s hs t b hb
    obtain ⟨h1, h2⟩ := hnormF _ (hmemU s hs t b hb)
    rw [h1]
    exact mul_le_mul_of_nonneg_left (hmM _ h2).1 (Real.exp_pos _).le
  have hratio : ∀ s ≥ S, ∀ t : ℝ, ∀ b ∈ ball (0 : ℂ) c, ∀ b' ∈ ball (0 : ℂ) c,
      ‖F (s, t, b')‖ ≤ Cr * ‖F (s, t, b)‖ := by
    intro s hs t b hb b' hb'
    obtain ⟨h1, h2⟩ := hnormF _ (hmemU s hs t b' hb')
    have hx := (hmM _ h2).2
    have ha1 := ha s hs t b hb
    have ha2 := ha s hs t b' hb'
    have e2 : Real.exp (2 * (G (s, t, b')).1) ≤
        Real.exp (2 * (G (s, t, b)).1) * Real.exp (4 * KΨ + 4) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.2
      have := abs_le.1 ha1
      have := abs_le.1 ha2
      linarith
    have e3 := hexpF s hs t b hb
    calc ‖F (s, t, b')‖ = Real.exp (2 * (G (s, t, b')).1) * ‖(G (s, t, b')).2‖ := h1
      _ ≤ (Real.exp (2 * (G (s, t, b)).1) * Real.exp (4 * KΨ + 4)) * |Mx| :=
          mul_le_mul e2 (hx.trans (le_abs_self _)) (norm_nonneg _) (by positivity)
      _ = (Real.exp (2 * (G (s, t, b)).1) * m) * Cr := by rw [hCr]; field_simp
      _ ≤ ‖F (s, t, b)‖ * Cr := mul_le_mul_of_nonneg_right e3 hCr0
      _ = Cr * ‖F (s, t, b)‖ := mul_comm _ _
  have hlower : ∀ s ≥ S, ∀ t : ℝ, ∀ b ∈ ball (0 : ℂ) c, ∀ v : ℝ × ℝ × ℂ,
      κ / 2 * ‖v‖ * ‖F (s, t, b)‖ ≤ |Kσ| * ‖fderiv ℝ F (s, t, b) v‖ := by
    intro s hs t b hb v
    set q : ℝ × ℝ × ℂ := (s, t, b)
    have hq := hmemU s hs t b hb
    have hFd : DifferentiableAt ℝ F q := (hFU q hq).1.differentiableAt (by simp)
    have hσd : DifferentiableAt ℝ (symplCoord H) (F q) :=
      (contDiffAt_symplCoord H hH (hFU q hq).2).differentiableAt (by simp)
    have hGd : DifferentiableAt ℝ G q := (hGU q hq).differentiableAt (by simp)
    have hMd : DifferentiableAt ℝ M q := hMs.contDiffAt.differentiableAt (by simp)
    have hDG : fderiv ℝ G q = (fderiv ℝ (symplCoord H) (F q)).comp (fderiv ℝ F q) :=
      fderiv_comp' q hσd hFd
    have hsub : fderiv ℝ (fun q => G q - M q) q = fderiv ℝ G q - fderiv ℝ M q :=
      fderiv_sub hGd hMd
    have hsmall : ‖fderiv ℝ (fun q => G q - M q) q‖ ≤ κ / 2 := by
      have := hS1c s (hSc1.trans hs) t b hb
      rw [norm_iteratedFDeriv_one] at this
      exact this.le
    have h1 : κ * ‖v‖ ≤ ‖fderiv ℝ M q v‖ := hκM s t b (ball_subset_closedBall hb) v
    have h2 : ‖fderiv ℝ M q v‖ ≤ ‖fderiv ℝ G q v‖ + κ / 2 * ‖v‖ := by
      have : fderiv ℝ M q v = fderiv ℝ G q v - fderiv ℝ (fun q => G q - M q) q v := by
        rw [hsub]; simp
      rw [this]
      exact (norm_sub_le _ _).trans (add_le_add le_rfl
        (((fderiv ℝ (fun q => G q - M q) q).le_opNorm v).trans
          (mul_le_mul_of_nonneg_right hsmall (norm_nonneg _))))
    have h3 : ‖fderiv ℝ G q v‖ ≤ ‖fderiv ℝ (symplCoord H) (F q)‖ * ‖fderiv ℝ F q v‖ := by
      rw [hDG, ContinuousLinearMap.comp_apply]; exact ContinuousLinearMap.le_opNorm _ _
    have h4 : ‖fderiv ℝ (symplCoord H) (F q)‖ * ‖F q‖ ≤ |Kσ| :=
      (hKσ _ (hFU q hq).2).trans (le_abs_self _)
    have h5 : κ / 2 * ‖v‖ ≤ ‖fderiv ℝ (symplCoord H) (F q)‖ * ‖fderiv ℝ F q v‖ := by linarith
    calc κ / 2 * ‖v‖ * ‖F q‖ ≤ ‖fderiv ℝ (symplCoord H) (F q)‖ * ‖fderiv ℝ F q v‖ * ‖F q‖ :=
          mul_le_mul_of_nonneg_right h5 (norm_nonneg _)
      _ = (‖fderiv ℝ (symplCoord H) (F q)‖ * ‖F q‖) * ‖fderiv ℝ F q v‖ := by ring
      _ ≤ |Kσ| * ‖fderiv ℝ F q v‖ := mul_le_mul_of_nonneg_right h4 (norm_nonneg _)
  refine ⟨S, c / 2, half_pos hc, fun n => ?_⟩
  have hrc : ball (0 : ℂ) (c / 2) ⊆ ball (0 : ℂ) c := ball_subset_ball (by linarith)
  -- region thresholds for order `n`
  set Sn : ℝ := S + ∑ i ∈ Finset.range (n + 1), |Sf i| with hSn
  have hSfn : ∀ i ≤ n, Sf i ≤ Sn := by
    intro i hi
    have : |Sf i| ≤ ∑ i ∈ Finset.range (n + 1), |Sf i| :=
      Finset.single_le_sum (f := fun i => |Sf i|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.2 (by omega))
    linarith [le_abs_self (Sf i)]
  have hcompact : ∀ i : ℕ, ∃ K, ∀ s ∈ Icc S Sn, ∀ t : ℝ, ∀ z ∈ closedBall (0 : ℂ) (c / 2),
      ‖iteratedFDeriv ℝ i G (s, t, z)‖ ≤ K := by
    intro i
    refine exists_bound_periodic (fun q => iteratedFDeriv ℝ i G q) S Sn (c / 2) ?_
      (fun s t z => hGper i s t z)
    intro q hq
    have hqU : q ∈ U := ⟨by simp only [mem_setOf_eq]; linarith [hq.1.1],
      by
        have := hq.2.2
        simp only [mem_closedBall, dist_zero_right] at this
        simp only [mem_setOf_eq, mem_ball, dist_zero_right]
        linarith⟩
    exact ((hGU q hqU).continuousAt_iteratedFDeriv (by exact_mod_cast le_top)).continuousWithinAt
  choose KA hKA using hcompact
  set Dn : ℝ := 1 + ∑ i ∈ Finset.range (n + 1), (|KA i| + |KM i| + 1) with hDn
  have hDn1 : 1 ≤ Dn := by
    have : 0 ≤ ∑ i ∈ Finset.range (n + 1), (|KA i| + |KM i| + 1) :=
      Finset.sum_nonneg fun _ _ => by positivity
    linarith
  have hterm : ∀ i ≤ n, |KA i| + |KM i| + 1 ≤ Dn := by
    intro i hi
    have : |KA i| + |KM i| + 1 ≤ ∑ i ∈ Finset.range (n + 1), (|KA i| + |KM i| + 1) :=
      Finset.single_le_sum (f := fun i => |KA i| + |KM i| + 1) (fun _ _ => by positivity)
        (Finset.mem_range.2 (by omega))
    linarith
  have hDG : ∀ s ≥ S, ∀ t : ℝ, ∀ b ∈ ball (0 : ℂ) (c / 2), ∀ i, 1 ≤ i → i ≤ n →
      ‖iteratedFDeriv ℝ i G (s, t, b)‖ ≤ Dn ^ i := by
    intro s hs t b hb i hi1 hin
    refine le_trans ?_ (le_self_pow₀ hDn1 (by omega))
    rcases le_or_gt s Sn with hsn | hsn
    · have := hKA i s ⟨hs, hsn⟩ t b (ball_subset_closedBall hb)
      have := hterm i hin
      linarith [le_abs_self (KA i), abs_nonneg (KM i)]
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      have hq := hmemU s hs t b (hrc hb)
      have hsplit : iteratedFDeriv ℝ (j + 1) G (s, t, b) =
          iteratedFDeriv ℝ (j + 1) (fun q => G q - M q) (s, t, b) +
            iteratedFDeriv ℝ (j + 1) M (s, t, b) := by
        rw [← iteratedFDeriv_add_apply
          (((hGU _ hq).sub hMs.contDiffAt).of_le (by exact_mod_cast le_top))
          (hMs.contDiffAt.of_le (by exact_mod_cast le_top))]
        congr 1
        funext q
        simp
      have e1 := hSf (j + 1) s ((hSfn (j + 1) hin).trans hsn.le) t b (hrc hb)
      have e2 := hKM j s t b (ball_subset_closedBall (hrc hb))
      have e3 := hterm (j + 1) hin
      have e4 : |KM j| + 1 ≤ Dn := by
        have := hterm j (by omega)
        linarith [abs_nonneg (KA j)]
      rw [hsplit]
      calc _ ≤ _ := norm_add_le _ _
        _ ≤ 1 + KM j := add_le_add e1.le e2
        _ ≤ Dn := by linarith [le_abs_self (KM j)]
  set CP : ℝ := ∑ i ∈ Finset.range (n + 1), |KP i| with hCP
  have hCP0 : 0 ≤ CP := Finset.sum_nonneg fun _ _ => abs_nonneg _
  set Cup : ℝ := n ! * CP * Dn ^ n * Cr / m with hCup
  have hCup0 : 0 ≤ Cup := by positivity
  refine ⟨Cup + Cr + Cr * 2 * |Kσ| / κ, fun s hs t b hb => ?_⟩
  have hbc := hrc hb
  have hq := hmemU s hs t b hbc
  have hN0 : 0 ≤ ‖Φ (cylEndAt w₀ s t, 0)‖ := norm_nonneg _
  have hrat := hratio s hs t b hbc 0 (mem_ball_self hc)
  refine ⟨hcyl s (by linarith) t, (hFU _ hq).2, (hFU _ hq).1, fun k hk => ?_, ?_, fun v => ?_⟩
  · -- derivative bounds via Faà di Bruno
    have hCk : ∀ i ≤ k, ‖iteratedFDeriv ℝ i expSmul (G (s, t, b))‖ ≤
        CP * Real.exp (2 * (G (s, t, b)).1) := by
      intro i hi
      have hx := (hnormF _ hq).2
      have := hKP i (G (s, t, b)).1 (G (s, t, b)).2 hx
      have hle : |KP i| ≤ CP := Finset.single_le_sum (f := fun i => |KP i|)
        (fun _ _ => abs_nonneg _) (Finset.mem_range.2 (by omega))
      calc _ ≤ KP i * Real.exp (2 * (G (s, t, b)).1) := by simpa using this
        _ ≤ CP * Real.exp (2 * (G (s, t, b)).1) :=
          mul_le_mul_of_nonneg_right ((le_abs_self _).trans hle) (Real.exp_pos _).le
    have key := fdb (f := expSmul) (X := G) (U := U) (V := univ) hUo isOpen_univ
      contDiff_expSmul.contDiffOn (fun q hq' => (hGU q hq').contDiffWithinAt)
      (mapsTo_univ _ _) hq hCk (fun i hi1 hik => hDG s hs t b hb i hi1 (hik.trans hk))
    rw [hFG] at key
    have he := hexpF s hs t b hbc
    have hEm : Real.exp (2 * (G (s, t, b)).1) ≤ ‖F (s, t, b)‖ / m := by
      rw [le_div_iff₀ hm]; exact he
    have hfac : (k ! : ℝ) ≤ n ! := by exact_mod_cast Nat.factorial_le hk
    have hpow : Dn ^ k ≤ Dn ^ n := pow_le_pow_right₀ hDn1 hk
    calc ‖iteratedFDeriv ℝ k F (s, t, b)‖
        ≤ k ! * (CP * Real.exp (2 * (G (s, t, b)).1)) * Dn ^ k := key
      _ ≤ n ! * (CP * (‖F (s, t, b)‖ / m)) * Dn ^ n := by gcongr
      _ = n ! * CP * Dn ^ n / m * ‖F (s, t, b)‖ := by ring
      _ ≤ n ! * CP * Dn ^ n / m * (Cr * ‖Φ (cylEndAt w₀ s t, 0)‖) := by
          gcongr
          exact hratio s hs t 0 (mem_ball_self hc) b hbc
      _ = Cup * ‖Φ (cylEndAt w₀ s t, 0)‖ := by rw [hCup]; ring
      _ ≤ (Cup + Cr + Cr * 2 * |Kσ| / κ) * ‖Φ (cylEndAt w₀ s t, 0)‖ := by
          gcongr; linarith [show 0 ≤ Cr * 2 * |Kσ| / κ by positivity]
  · calc ‖Φ (cylEndAt w₀ s t, 0)‖ ≤ Cr * ‖F (s, t, b)‖ := hrat
      _ ≤ (Cup + Cr + Cr * 2 * |Kσ| / κ) * ‖Φ (cylEndAt w₀ s t, b)‖ := by
          gcongr; linarith [show 0 ≤ Cr * 2 * |Kσ| / κ by positivity]
  · have hl := hlower s hs t b hbc v
    have hDv : 0 ≤ ‖fderiv ℝ F (s, t, b) v‖ := norm_nonneg _
    calc ‖Φ (cylEndAt w₀ s t, 0)‖ * ‖v‖ ≤ Cr * ‖F (s, t, b)‖ * ‖v‖ :=
          mul_le_mul_of_nonneg_right hrat (norm_nonneg _)
      _ = Cr * 2 / κ * (κ / 2 * ‖v‖ * ‖F (s, t, b)‖) := by field_simp
      _ ≤ Cr * 2 / κ * (|Kσ| * ‖fderiv ℝ F (s, t, b) v‖) := by gcongr
      _ = Cr * 2 * |Kσ| / κ * ‖fderiv ℝ F (s, t, b) v‖ := by ring
      _ ≤ (Cup + Cr + Cr * 2 * |Kσ| / κ) * ‖fderiv ℝ F (s, t, b) v‖ := by
          gcongr; linarith

end KBC

end

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric Set
open scoped ContDiff

theorem solution (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (Γ₀ : Finset ℂ) (u₀ : ℂ → V 1)
    (hΓ : (Γ₀ : Set ℂ) ⊆ ball 0 1) (c : ℝ) (Φ : ℂ × ℂ → V 1)
    (hΦ : IsGraphChart H e ρ Γ₀ u₀ c Φ) (w₀ : ℂ) (hw₀ : w₀ ∈ Γ₀) :
    ∃ S : ℝ, ∃ r > 0, ∀ n : ℕ, ∃ C : ℝ, ∀ s ≥ S, ∀ t : ℝ, ∀ b ∈ ball (0 : ℂ) r,
      cylEndAt w₀ s t ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ) ∧
      Φ (cylEndAt w₀ s t, b) ≠ 0 ∧
      ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × ℂ => Φ (cylEndAt w₀ q.1 q.2.1, q.2.2)) (s, t, b) ∧
      (∀ k ≤ n, ‖iteratedFDeriv ℝ k (fun q : ℝ × ℝ × ℂ => Φ (cylEndAt w₀ q.1 q.2.1, q.2.2))
        (s, t, b)‖ ≤ C * ‖Φ (cylEndAt w₀ s t, 0)‖) ∧
      ‖Φ (cylEndAt w₀ s t, 0)‖ ≤ C * ‖Φ (cylEndAt w₀ s t, b)‖ ∧
      ∀ v : ℝ × ℝ × ℂ, ‖Φ (cylEndAt w₀ s t, 0)‖ * ‖v‖ ≤
        C * ‖fderiv ℝ (fun q : ℝ × ℝ × ℂ => Φ (cylEndAt w₀ q.1 q.2.1, q.2.2)) (s, t, b) v‖ :=
  KBC.hc_main H hH e ρ Γ₀ u₀ hΓ c Φ hΦ w₀ hw₀
