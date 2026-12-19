-- Prove2me | solution 1 for FiniteEnergyPlane.expDecayCInfty_prodMk
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-19T07:10:32.388799+00:00
-- url     : https://prove2.me/submissions/69427563-bb9e-48df-b65a-1783ee8b4be5

import Definitions.hex_98.hex_ce.Def_FiniteEnergyPlane_Asymptotics
import Definitions.hex_33.hex_0c.Def_FiniteEnergyPlane_Tube
import Definitions.hex_10.hex_9f.Def_FiniteEnergyPlane_Winding
import Theorems.hex_fc.hex_40.Thm_FiniteEnergyPlane_expDecayCInftyTube_comp_sub
import Theorems.hex_3a.hex_c7.Thm_FiniteEnergyPlane_expDecayCInfty_comp_left



/-!
# Tube decay algebra (local): lifting decay on the end to the tube, pairs, zero.
-/

namespace FiniteEnergyPlane

open Filter Topology Metric Set
open scoped ContDiff

noncomputable section

namespace SMD

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The projection `(s, t, w) ↦ (s, t)`. -/
def pr : ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℂ)).prod
    ((ContinuousLinearMap.fst ℝ ℝ ℂ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℂ)))

@[simp] lemma pr_apply (q : ℝ × ℝ × ℂ) : pr q = (q.1, q.2.1) := rfl

lemma norm_pr_le : ‖pr‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q => by
    simp only [pr_apply, one_mul]
    refine max_le (norm_fst_le q) ((norm_fst_le q.2).trans (norm_snd_le q))

/-- Decay on the end lifts to the tube (constant in `w`). -/
lemma expDecayCInftyTube_of_expDecayCInfty {h : ℝ × ℝ → F} {b : ℝ} (hh : ExpDecayCInfty h b)
    (ρ : ℝ) : ExpDecayCInftyTube (fun q : ℝ × ℝ × ℂ => h (q.1, q.2.1)) ρ b := by
  obtain ⟨⟨s₀, hs⟩, hl⟩ := hh
  set O : Set (ℝ × ℝ) := Ioi s₀ ×ˢ univ with hO
  have hOo : IsOpen O := isOpen_Ioi.prod isOpen_univ
  have hpre : IsOpen (pr ⁻¹' O) := hOo.preimage pr.continuous
  refine ⟨⟨s₀, (hs.comp pr.contDiff.contDiffOn ?_)⟩, fun m => ?_⟩
  · rintro ⟨s, t, w⟩ ⟨hs', -, -⟩
    exact ⟨hs', trivial⟩
  obtain ⟨C, s₁, hC⟩ := hl m
  refine ⟨|C|, max s₁ (s₀ + 1), fun s hs1 t w _ => ?_⟩
  have hsO : pr (s, t, w) ∈ O := ⟨by simp; linarith [le_max_right s₁ (s₀ + 1)], trivial⟩
  have e := ContinuousLinearMap.iteratedFDerivWithin_comp_right pr hs hOo.uniqueDiffOn
    hpre.uniqueDiffOn hsO (i := m) (by exact_mod_cast le_top)
  rw [iteratedFDerivWithin_of_isOpen m hpre hsO, iteratedFDerivWithin_of_isOpen m hOo hsO] at e
  have e' : (fun q : ℝ × ℝ × ℂ => h (q.1, q.2.1)) = h ∘ pr := rfl
  rw [e', e]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have hprod : ∏ _i : Fin m, ‖pr‖ ≤ 1 :=
    Finset.prod_le_one (fun _ _ => norm_nonneg _) fun _ _ => norm_pr_le
  have h1 := hC s (le_trans (le_max_left _ _) hs1) t
  simp only [pr_apply] at h1 ⊢
  calc ‖iteratedFDeriv ℝ m h (s, t)‖ * ∏ _i : Fin m, ‖pr‖ ≤ (|C| * Real.exp (-(b * s))) * 1 :=
        mul_le_mul (h1.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le))
          hprod (Finset.prod_nonneg fun _ _ => norm_nonneg _)
          (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)
    _ = |C| * Real.exp (-(b * s)) := mul_one _

/-- The zero function decays. -/
lemma expDecayCInftyTube_zero (ρ b : ℝ) :
    ExpDecayCInftyTube (fun _ : ℝ × ℝ × ℂ => (0 : F)) ρ b :=
  ⟨⟨0, contDiffOn_const⟩, fun m => ⟨0, 0, fun s _ t w _ => by
    rw [show (fun _ : ℝ × ℝ × ℂ => (0 : F)) = fun _ => (0 : F) from rfl]
    simp [iteratedFDeriv_const_of_ne, iteratedFDeriv_zero_fun]⟩⟩

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Pairs of decaying maps decay. -/
lemma expDecayCInftyTube_prod {f₁ : ℝ × ℝ × ℂ → F} {f₂ : ℝ × ℝ × ℂ → G} {ρ b : ℝ}
    (h₁ : ExpDecayCInftyTube f₁ ρ b) (h₂ : ExpDecayCInftyTube f₂ ρ b) :
    ExpDecayCInftyTube (fun q => (f₁ q, f₂ q)) ρ b := by
  obtain ⟨⟨s₁, hs₁⟩, hl₁⟩ := h₁
  obtain ⟨⟨s₂, hs₂⟩, hl₂⟩ := h₂
  set S : ℝ := max s₁ s₂
  have hsub₁ : (Ioi S ×ˢ (univ : Set ℝ) ×ˢ ball (0 : ℂ) ρ : Set (ℝ × ℝ × ℂ)) ⊆
      Ioi s₁ ×ˢ univ ×ˢ ball (0 : ℂ) ρ :=
    prod_mono (Ioi_subset_Ioi (le_max_left _ _)) subset_rfl
  have hsub₂ : (Ioi S ×ˢ (univ : Set ℝ) ×ˢ ball (0 : ℂ) ρ : Set (ℝ × ℝ × ℂ)) ⊆
      Ioi s₂ ×ˢ univ ×ˢ ball (0 : ℂ) ρ :=
    prod_mono (Ioi_subset_Ioi (le_max_right _ _)) subset_rfl
  refine ⟨⟨S, (hs₁.mono hsub₁).prodMk (hs₂.mono hsub₂)⟩, fun m => ?_⟩
  obtain ⟨C₁, t₁, hC₁⟩ := hl₁ m
  obtain ⟨C₂, t₂, hC₂⟩ := hl₂ m
  refine ⟨|C₁| + |C₂|, max (max t₁ t₂) (S + 1), fun s hs t w hw => ?_⟩
  have hsS : S < s := by linarith [le_max_right (max t₁ t₂) (S + 1)]
  have hq : ((s, t, w) : ℝ × ℝ × ℂ) ∈ Ioi S ×ˢ univ ×ˢ ball (0 : ℂ) ρ := ⟨hsS, trivial, hw⟩
  have ho : IsOpen (Ioi S ×ˢ (univ : Set ℝ) ×ˢ ball (0 : ℂ) ρ : Set (ℝ × ℝ × ℂ)) := isOpen_Ioi.prod (isOpen_univ.prod isOpen_ball)
  have ha₁ : ContDiffAt ℝ ∞ f₁ (s, t, w) := (hs₁.mono hsub₁).contDiffAt (ho.mem_nhds hq)
  have ha₂ : ContDiffAt ℝ ∞ f₂ (s, t, w) := (hs₂.mono hsub₂).contDiffAt (ho.mem_nhds hq)
  rw [iteratedFDeriv_prodMk ha₁ ha₂ (by exact_mod_cast le_top),
    ContinuousMultilinearMap.opNorm_prod]
  have e := (Real.exp_pos (-(b * s))).le
  have b₁ := hC₁ s (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hs) t w hw
  have b₂ := hC₂ s (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hs) t w hw
  have c₁ : C₁ * Real.exp (-(b * s)) ≤ |C₁| * Real.exp (-(b * s)) :=
    mul_le_mul_of_nonneg_right (le_abs_self _) e
  have c₂ : C₂ * Real.exp (-(b * s)) ≤ |C₂| * Real.exp (-(b * s)) :=
    mul_le_mul_of_nonneg_right (le_abs_self _) e
  have d₁ := mul_nonneg (abs_nonneg C₁) e
  have d₂ := mul_nonneg (abs_nonneg C₂) e
  refine max_le ?_ ?_ <;> nlinarith

end SMD

end

end FiniteEnergyPlane

namespace FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff Real

/-- The slice `(s, t) ↦ (s, t, 0)`. -/
noncomputable def tubIn : ℝ × ℝ →L[ℝ] ℝ × ℝ × ℂ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod 0)

lemma tubIn_apply (q : ℝ × ℝ) : tubIn q = (q.1, q.2, 0) := rfl

lemma norm_tubIn_le : ‖tubIn‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q => by
    rw [tubIn_apply, one_mul]
    exact max_le (norm_fst_le q) (max_le (norm_snd_le q) (by simp))

lemma tub_slice {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ × ℝ × ℂ → F}
    {ρ b : ℝ} (hρ : 0 < ρ) (hf : ExpDecayCInftyTube f ρ b) :
    ExpDecayCInfty (fun p : ℝ × ℝ => f (p.1, p.2, 0)) b := by
  obtain ⟨⟨s₀, hs⟩, hl⟩ := hf
  set O : Set (ℝ × ℝ × ℂ) := Ioi s₀ ×ˢ univ ×ˢ ball (0 : ℂ) ρ with hO
  have hOo : IsOpen O := isOpen_Ioi.prod (isOpen_univ.prod isOpen_ball)
  have hpre : IsOpen (tubIn ⁻¹' O) := hOo.preimage tubIn.continuous
  refine ⟨⟨s₀, (hs.comp tubIn.contDiff.contDiffOn ?_)⟩, fun m => ?_⟩
  · rintro ⟨s, t⟩ ⟨hs', -⟩
    exact ⟨hs', trivial, by simp [tubIn_apply, hρ]⟩
  obtain ⟨C, s₁, hC⟩ := hl m
  refine ⟨|C|, max s₁ (s₀ + 1), fun s hs1 t => ?_⟩
  have hsO : tubIn (s, t) ∈ O :=
    ⟨by simp [tubIn_apply]; linarith [le_max_right s₁ (s₀ + 1)], trivial, by
      simp [tubIn_apply, hρ]⟩
  have e := ContinuousLinearMap.iteratedFDerivWithin_comp_right tubIn hs hOo.uniqueDiffOn
    hpre.uniqueDiffOn hsO (i := m) (by exact_mod_cast le_top)
  rw [iteratedFDerivWithin_of_isOpen m hpre hsO, iteratedFDerivWithin_of_isOpen m hOo hsO] at e
  have e' : (fun p : ℝ × ℝ => f (p.1, p.2, 0)) = f ∘ tubIn := rfl
  rw [e', e]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have hprod : ∏ _i : Fin m, ‖tubIn‖ ≤ 1 :=
    Finset.prod_le_one (fun _ _ => norm_nonneg _) fun _ _ => norm_tubIn_le
  have h1 := hC s (le_trans (le_max_left _ _) hs1) t 0 (by simp [hρ])
  simp only [tubIn_apply] at h1 ⊢
  calc ‖iteratedFDeriv ℝ m f (s, t, 0)‖ * ∏ _i : Fin m, ‖tubIn‖
      ≤ (|C| * Real.exp (-(b * s))) * 1 :=
        mul_le_mul (h1.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le))
          hprod (Finset.prod_nonneg fun _ _ => norm_nonneg _)
          (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)
    _ = |C| * Real.exp (-(b * s)) := mul_one _

theorem expDecayCInfty_comp_sub_aux {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (G : E → F) (U : Set E) (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U) (b : ℝ) (hb : 0 < b)
    (g : ℝ → E) (hg : ContDiff ℝ ∞ g) (hgper : Function.Periodic g 1) (hgU : ∀ t, g t ∈ U)
    (f : ℝ × ℝ → E) (hf : ExpDecayCInfty (fun p : ℝ × ℝ => f p - g p.2) b) :
    ExpDecayCInfty (fun p : ℝ × ℝ => G (f p) - G (g p.2)) b :=
  tub_slice one_pos (expDecayCInftyTube_comp_sub G U hU hG 1 b one_pos hb (fun q => g q.1)
    (hg.comp contDiff_fst).contDiffOn (fun t _ => hgper t) (fun t _ _ => hgU t)
    (fun q => f (q.1, q.2.1)) (SMD.expDecayCInftyTube_of_expDecayCInfty hf 1))

/-- `e^{-2π(s+it)}` as a function on `ℝ × ℝ`. -/
noncomputable def tubE (q : ℝ × ℝ) : ℂ := cylEndAt 0 q.1 q.2

lemma tubE_eq (q : ℝ × ℝ) :
    tubE q = Complex.exp ((-(2 * π) : ℂ) * (q.1 : ℂ) + (-(2 * π) * Complex.I : ℂ) * (q.2 : ℂ)) := by
  simp only [tubE, cylEndAt, cwLoop, zero_add]
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  congr 1; push_cast; ring

lemma tubE_add (p q : ℝ × ℝ) : tubE (p + q) = tubE q * tubE p := by
  rw [tubE_eq, tubE_eq, tubE_eq, ← Complex.exp_add]
  congr 1; simp; ring

lemma contDiff_tubE : ContDiff ℝ ∞ tubE := by
  have hr : ContDiff ℝ ∞ (fun x : ℝ => (x : ℂ)) := Complex.ofRealCLM.contDiff
  rw [show tubE = _ from funext tubE_eq]
  fun_prop

lemma norm_tubE (s t : ℝ) : ‖tubE (s, t)‖ = Real.exp (-(2 * π * s)) := by
  rw [tubE_eq, Complex.norm_exp]; congr 1; simp

lemma tubE_decay : ExpDecayCInfty tubE (2 * π) := by
  refine ⟨⟨0, contDiff_tubE.contDiffOn⟩, fun m => ⟨‖iteratedFDeriv ℝ m tubE 0‖, 0, fun s _ t => ?_⟩⟩
  have h := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := tubE) m (s, t) 0
  rw [show (fun z => tubE (z + (s, t))) = tubE (s, t) • tubE from
    funext fun z => by rw [tubE_add]; rfl, zero_add] at h
  rw [← h, iteratedFDeriv_const_smul_apply (contDiff_tubE.contDiffAt.of_le (by exact_mod_cast le_top)),
    norm_smul, norm_tubE, mul_comm]

theorem expDecayCInfty_comp_cylEndAt_sub_aux {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : ℂ → F) (w : ℂ) (r : ℝ) (hr : 0 < r) (hg : ContDiffOn ℝ ∞ g (ball w r)) :
    ExpDecayCInfty (fun p : ℝ × ℝ => g (cylEndAt w p.1 p.2) - g w) (2 * π) := by
  have h := expDecayCInfty_comp_left (fun h : ℂ => g (w + h) - g w) r hr
    ((hg.comp (contDiff_const.add contDiff_id).contDiffOn fun h hh => by
      simpa [dist_eq_norm] using hh).sub contDiffOn_const) (by simp) tubE (2 * π)
    (by positivity) tubE_decay
  refine (show (fun p : ℝ × ℝ => g (cylEndAt w p.1 p.2) - g w) = _ from funext fun p => ?_) ▸ h
  simp [tubE, cylEndAt, cwLoop]

end FiniteEnergyPlane

namespace FiniteEnergyPlane

theorem expDecayCInfty_prodMk_aux {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f₁ : ℝ × ℝ → F} {f₂ : ℝ × ℝ → G} {b : ℝ}
    (h₁ : ExpDecayCInfty f₁ b) (h₂ : ExpDecayCInfty f₂ b) :
    ExpDecayCInfty (fun p : ℝ × ℝ => (f₁ p, f₂ p)) b :=
  tub_slice one_pos (SMD.expDecayCInftyTube_prod (SMD.expDecayCInftyTube_of_expDecayCInfty h₁ 1)
    (SMD.expDecayCInftyTube_of_expDecayCInfty h₂ 1))

end FiniteEnergyPlane

open FiniteEnergyPlane

open scoped ContDiff

theorem solution {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f₁ : ℝ × ℝ → F} {f₂ : ℝ × ℝ → G} {b : ℝ}
    (h₁ : ExpDecayCInfty f₁ b) (h₂ : ExpDecayCInfty f₂ b) :
    ExpDecayCInfty (fun p : ℝ × ℝ => (f₁ p, f₂ p)) b :=
  expDecayCInfty_prodMk_aux h₁ h₂
