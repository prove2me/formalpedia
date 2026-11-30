-- Prove2me | solution 1 for Roberts1997.RWM.accRateN_tendsto
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T23:45:36.758124+00:00
-- url     : https://prove2.me/submissions/7d3d0fc5-3ab1-4c9c-8cc5-2fb8035a12b6

import Definitions.hex_90.hex_77.Def_Roberts1997_RWM_LibB3c
import Definitions.hex_f0.hex_28.Def_Roberts1997_RWM_IsRegularTarget
import Definitions.hex_ca.hex_87.Def_Roberts1997_RWM_Target
import Definitions.hex_eb.hex_1f.Def_Roberts1997_RWM_Speed

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

namespace Roberts1997.RWM.H

open Roberts1997.RWM.B3

variable {f : ℝ → ℝ}

lemma gauss_affine (c a : ℝ) :
    (gaussianReal 0 1).map (fun z => c + Real.sqrt a * z) = gaussianReal c a.toNNReal := by
  have h1 : (fun z => c + Real.sqrt a * z) = (fun z => c + z) ∘ (fun z => Real.sqrt a * z) := rfl
  rw [h1, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
    gaussianReal_map_const_add]
  congr 1
  · ring
  · ext
    simp only [NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_one, mul_one, Real.coe_toNNReal']
    by_cases h : 0 ≤ a
    · rw [Real.sq_sqrt h, max_eq_left h]
    · push_neg at h
      rw [Real.sqrt_eq_zero'.2 h.le, max_eq_right h.le]; ring

lemma proposal_eq (n : ℕ) (l : ℝ) (x : Fin n → ℝ) :
    proposal n l x = (gam n).map (fun ξ => x + Real.sqrt (sigmaSq n l) • ξ) := by
  have h : (fun ξ : Fin n → ℝ => x + Real.sqrt (sigmaSq n l) • ξ) =
      (fun ξ i => (fun z => x i + Real.sqrt (sigmaSq n l) * z) (ξ i)) := by
    ext ξ i; simp
  rw [h]
  change _ = Measure.map _ (Measure.pi fun _ : Fin n => gaussianReal 0 1)
  rw [Measure.pi_map_pi (f := fun i z => x i + Real.sqrt (sigmaSq n l) * z) (fun i => by fun_prop)]
  unfold proposal
  congr 1; ext1 i
  rw [gauss_affine]

lemma accept_x_meas (hf : IsRegularTarget f) (n : ℕ) (x : Fin n → ℝ) :
    Measurable (fun y => accept f n x y) := by
  unfold accept
  exact measurable_const.min ((targetDens_measurable hf n).div_const _)

lemma inner_eq (hf : IsRegularTarget f) (n : ℕ) (l : ℝ) (x : Fin n → ℝ) :
    ∫ y, accept f n x y ∂(proposal n l x) =
      ∫ ξ, accept f n x (x + Real.sqrt (sigmaSq n l) • ξ) ∂(gam n) := by
  rw [proposal_eq, integral_map (by fun_prop) (accept_x_meas hf n x).aestronglyMeasurable]

lemma inner_meas (hf : IsRegularTarget f) (n : ℕ) (l : ℝ) :
    Measurable (fun x : Fin n → ℝ => ∫ y, accept f n x y ∂(proposal n l x)) := by
  have : (fun x : Fin n → ℝ => ∫ y, accept f n x y ∂(proposal n l x)) =
      (fun x => ∫ ξ, accept f n x (x + Real.sqrt (sigmaSq n l) • ξ) ∂(gam n)) := by
    funext x; exact inner_eq hf n l x
  rw [this]
  exact ((accept_measurable hf n _).stronglyMeasurable.integral_prod_right'
    (ν := gam n)).measurable

lemma inner_mem (hf : IsRegularTarget f) (n : ℕ) (l : ℝ) (x : Fin n → ℝ) :
    0 ≤ ∫ y, accept f n x y ∂(proposal n l x) ∧ ∫ y, accept f n x y ∂(proposal n l x) ≤ 1 := by
  rw [inner_eq hf]
  have hm : Measurable (fun ξ : Fin n → ℝ => accept f n x (x + Real.sqrt (sigmaSq n l) • ξ)) :=
    (accept_x_meas hf n x).comp (by fun_prop)
  have hi : Integrable (fun ξ : Fin n → ℝ => accept f n x (x + Real.sqrt (sigmaSq n l) • ξ))
      (gam n) := by
    refine (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable (ae_of_all _ fun ξ => ?_)
    have := accept_mem hf x (x + Real.sqrt (sigmaSq n l) • ξ)
    rw [Real.norm_eq_abs, abs_of_nonneg this.1]; exact this.2
  refine ⟨integral_nonneg (fun ξ => (accept_mem hf _ _).1), ?_⟩
  have h := integral_mono hi (integrable_const (1 : ℝ)) (fun ξ => (accept_mem hf x
    (x + Real.sqrt (sigmaSq n l) • ξ)).2)
  simpa using h

lemma inner_split (hf : IsRegularTarget f) (m : ℕ) (l : ℝ) (x : Fin (m + 1) → ℝ) :
    ∫ y, accept f (m + 1) x y ∂(proposal (m + 1) l x) =
      ∫ p, gmin ((Real.log (f (x 0 + Real.sqrt (sigmaSq (m + 1) l) * p.1)) - Real.log (f (x 0)))
        + Wf f (Real.sqrt (sigmaSq (m + 1) l)) (fun j => x j.succ) p.2) ∂(Pm m) := by
  rw [inner_eq hf, split_integral]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  simp only
  rw [accept_eq_gmin hf, sum_cons]
  rfl

/-- Removing the first coordinate's contribution to the log acceptance ratio. -/
lemma E_D {m : ℕ} {D : ℝ → ℝ} (hD : Measurable D) {W : (Fin m → ℝ) → ℝ} (hW : Measurable W)
    (s B : ℝ) (hB : 0 ≤ B) (hDb : ∀ a, |D a| ≤ |s| * |a| + B * a ^ 2) :
    |∫ p, gmin (D p.1 + W p.2) ∂(Pm m) - ∫ η, gmin (W η) ∂(gam m)| ≤ |s| + B := by
  have i1 : Integrable (fun p : ℝ × (Fin m → ℝ) => gmin (D p.1 + W p.2)) (Pm m) :=
    integrable_gmin_comp _ ((hD.comp measurable_fst).add (hW.comp measurable_snd))
  have i2 : Integrable (fun p : ℝ × (Fin m → ℝ) => gmin (W p.2)) (Pm m) :=
    integrable_gmin_comp _ (hW.comp measurable_snd)
  have hsnd : ∫ η, gmin (W η) ∂(gam m) = ∫ p, gmin (W p.2) ∂(Pm m) := by
    symm
    change ∫ p, gmin (W p.2) ∂((gaussianReal 0 1).prod (gam m)) = _
    rw [integral_fun_snd (fun η => gmin (W η))]; simp
  rw [hsnd, ← integral_sub i1 i2]
  refine abs_integral_le_integral_abs.trans ?_
  have i3 : Integrable (fun p : ℝ × (Fin m → ℝ) => |s| / 2 + (|s| / 2 + B) * |p.1| ^ 2) (Pm m) :=
    (integrable_const _).add ((integrable_fst_abs_pow m 2).const_mul _)
  refine (integral_mono (i1.sub i2).abs i3 (fun p => ?_)).trans ?_
  · simp only [Pi.sub_apply]
    have h1 : |gmin (D p.1 + W p.2) - gmin (W p.2)| ≤ |D p.1| :=
      (gmin_lip _ _).trans (le_of_eq (by ring_nf))
    have h2 := hDb p.1
    have h3 : |s| * |p.1| ≤ |s| / 2 + |s| / 2 * |p.1| ^ 2 := by
      have := abs_nonneg s
      nlinarith [sq_nonneg (|p.1| - 1)]
    have h4 : p.1 ^ 2 = |p.1| ^ 2 := (sq_abs _).symm
    rw [h4] at h2
    linarith
  · rw [integral_add (integrable_const _) ((integrable_fst_abs_pow m 2).const_mul _),
      integral_const_mul, int_fst (fun a => |a| ^ 2)]
    have h2 : ∫ a, |a| ^ 2 ∂(gaussianReal 0 1) = 1 := by
      simp_rw [sq_abs]; exact gauss_abs_moments.2.1
    rw [h2]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, mul_one]
    linarith

/-- Pointwise estimate of the conditional acceptance probability. -/
lemma acc_pt (hf : IsRegularTarget f) {K1 : ℝ} (hK10 : 0 ≤ K1)
    (hK1 : ∀ y h : ℝ, |Real.log (f (y + h)) - Real.log (f y) - logD f y * h| ≤ K1 * h ^ 2)
    (m : ℕ) (l : ℝ) (x : Fin (m + 1) → ℝ) (σ : ℝ) (hσ : σ = Real.sqrt (sigmaSq (m + 1) l))
    (hv : 0 < ∑ j : Fin m, (σ * logD f (x j.succ)) ^ 2) :
    |∫ y, accept f (m + 1) x y ∂(proposal (m + 1) l x) -
        psi (∑ j : Fin m, σ ^ 2 * logD2 f (x j.succ) / 2) (∑ j : Fin m, (σ * logD f (x j.succ)) ^ 2)|
      ≤ |σ * logD f (x 0)| + K1 * σ ^ 2 +
        ((∑ j : Fin m, ∫ z, |rem2 f (x j.succ) (σ * z)| ∂(gaussianReal 0 1)) +
          Real.sqrt (2 * ∑ j : Fin m, (σ ^ 2 * logD2 f (x j.succ) / 2) ^ 2)) := by
  set y : Fin m → ℝ := fun j => x j.succ with hy
  rw [inner_split hf, ← hσ]
  have h4 := E_D (D_measurable hf (x 0) σ) (Wf_measurable hf σ y) (σ * logD f (x 0)) (K1 * σ ^ 2)
    (by positivity) (D_bound2 hK1 (x 0) σ)
  have hWG := WG_bound hf σ y
  have hg := (gen_gauss_approx (gam m) (Wf_measurable hf σ y) (Gf_measurable σ y)
    (∑ j : Fin m, σ ^ 2 * logD2 f (y j) / 2) (∑ j : Fin m, (σ * logD f (y j)) ^ 2) hv
    (G_law m _ (fun j => σ * logD f (y j))) hWG.1 _ hWG.2).1
  unfold psi
  calc _ ≤ |∫ p, gmin ((Real.log (f (x 0 + σ * p.1)) - Real.log (f (x 0))) + Wf f σ y p.2) ∂(Pm m)
          - ∫ η, gmin (Wf f σ y η) ∂(gam m)| +
        |∫ η, gmin (Wf f σ y η) ∂(gam m) - ∫ z, gmin z ∂(gaussianReal
          (∑ j : Fin m, σ ^ 2 * logD2 f (y j) / 2) (∑ j : Fin m, (σ * logD f (y j)) ^ 2).toNNReal)| :=
        abs_sub_le _ _ _
    _ ≤ _ := by linarith

/-- `L¹(π_n)` convergence of the conditional acceptance probability on `{|x₁| < r}`. -/
theorem acc_L1 (hf : IsRegularTarget f) (l : ℝ) (hl : 0 < l) (r : ℝ) :
    Tendsto (fun N : ℕ => ∫ x in {x : Fin N → ℝ | |first x| < r},
      |∫ y, accept f N x y ∂(proposal N l x) - accRate f l| ∂(target f N)) atTop (𝓝 0) := by
  obtain ⟨K1, hK10, hK1⟩ := taylor1 hf
  obtain ⟨K, hK0, hKl, hK⟩ := logD_lip hf
  have hI := fisherI_pos hf
  have hΦ0 := Phi_mem (-(l * Real.sqrt (fisherI f)) / 2)
  set Cr := |logD f 0| + K * |r| with hCrd
  have hCr0 : 0 ≤ Cr := by positivity
  have hacc : accRate f l = 2 * Phi (-(l * Real.sqrt (fisherI f)) / 2) := rfl
  refine L1_tendsto hf l (fun N x => ∫ y, accept f N x y ∂(proposal N l x) - accRate f l)
    (fun N => (inner_meas hf N l).sub measurable_const) r 2 (by norm_num) ?_ ?_
  · intro N _ x _
    have h := inner_mem hf N l x
    show |∫ y, accept f N x y ∂(proposal N l x) - accRate f l| ≤ 2
    rw [hacc, abs_le]; constructor <;> linarith [hΦ0.1, hΦ0.2]
  · intro ε hε
    obtain ⟨η1, hη1, hcont⟩ := cont_RS hf l hl (ε / 4) (by positivity)
    set η := min (fisherI f / 2) (min η1 (ε / 4)) with hηd
    have hη : 0 < η := lt_min (by positivity) (lt_min hη1 (by positivity))
    set S := l * Cr + K1 * l ^ 2 + l ^ 2 * K + 1 with hSd
    have hS : 0 < S := by positivity
    obtain ⟨m0, hm0, hρ⟩ := inv_sqrt_small ((ε / 2) / S) (by positivity)
    refine ⟨η, hη, m0 + 1, fun N hN x hx hR hS' hE => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
    show |∫ y, accept f (m + 1) x y ∂(proposal (m + 1) l x) - accRate f l| ≤ ε
    have hm : m0 ≤ m := by omega
    have hm1 : 1 ≤ m := by omega
    obtain ⟨hu, hu'⟩ := hρ m hm
    have hc := logD_bound_r K r hK0 hKl (x 0)
      (by rw [first_eq_zero] at hx; exact hx.le.trans (le_abs_self r))
    have hηI : η ≤ fisherI f / 2 := min_le_left _ _
    have hη1' : η ≤ η1 := (min_le_right _ _).trans (min_le_left _ _)
    have hη2 : η ≤ ε / 4 := (min_le_right _ _).trans (min_le_right _ _)
    set σ := Real.sqrt (sigmaSq (m + 1) l) with hσ
    obtain ⟨g1, g2, -, -, g5, -, -, -, g9⟩ := good_common hf hl hK0 hK hm1 x hηI hR hE σ hσ
    obtain ⟨-, -, f3, f4, -, -⟩ := good_facts hl hm1 x hK0 hK σ hσ
    have key := acc_pt hf hK10 hK1 m l x σ hσ g5
    rw [f3, f4] at key
    obtain ⟨c1, _⟩ := hcont _ _ (hR.trans hη1') (hS'.trans hη1')
    have hsm : 0 < Real.sqrt m := Real.sqrt_pos.2 (by exact_mod_cast (show 0 < m by omega))
    set u := 1 / Real.sqrt m with hud
    set w := 1 / (m : ℝ) with hwd
    have hσ0 : 0 ≤ σ := Real.sqrt_nonneg _
    have e1 : |σ * logD f (x 0)| ≤ l * Cr * u := by
      rw [abs_mul, abs_of_nonneg hσ0, g1, hud]
      calc l / Real.sqrt m * |logD f (x 0)| ≤ l / Real.sqrt m * Cr :=
            mul_le_mul_of_nonneg_left hc (by positivity)
        _ = l * Cr * (1 / Real.sqrt m) := by ring
    have e2 : K1 * σ ^ 2 ≤ K1 * l ^ 2 * u := by
      rw [g2]
      calc K1 * (l ^ 2 / m) = K1 * l ^ 2 * w := by rw [hwd]; ring
        _ ≤ K1 * l ^ 2 * u := mul_le_mul_of_nonneg_left hu' (by positivity)
    have e3 : l ^ 2 * K / Real.sqrt m = l ^ 2 * K * u := by rw [hud]; ring
    have q2 : (l * Cr + K1 * l ^ 2 + l ^ 2 * K) * u ≤ ε / 2 :=
      (mul_le_mul_of_nonneg_left hu (by positivity)).trans
        (frac_le (by positivity) (by rw [hSd]; linarith) hS (by positivity))
    have q2' : (l * Cr + K1 * l ^ 2 + l ^ 2 * K) * u =
        l * Cr * u + K1 * l ^ 2 * u + l ^ 2 * K * u := by ring
    have hsplit : |∫ y, accept f (m + 1) x y ∂(proposal (m + 1) l x) - accRate f l| ≤
        |∫ y, accept f (m + 1) x y ∂(proposal (m + 1) l x) -
          psi (-(l ^ 2 * Sn f (m + 1) x) / 2) (l ^ 2 * Rn f (m + 1) x)| +
        |psi (-(l ^ 2 * Sn f (m + 1) x) / 2) (l ^ 2 * Rn f (m + 1) x) - accRate f l| :=
      abs_sub_le _ _ _
    rw [hacc] at hsplit ⊢
    linarith

lemma tail_small (hf : IsRegularTarget f) :
    Tendsto (fun k : ℕ => (fLaw f).real {y : ℝ | (k : ℝ) ≤ |y|}) atTop (𝓝 0) := by
  have : IsProbabilityMeasure (fLaw f) := fLaw_isProb_B3 hf
  have hT := tendsto_measure_iInter_atTop (μ := fLaw f)
    (s := fun k : ℕ => {y : ℝ | (k : ℝ) ≤ |y|})
    (fun k => (measurableSet_le measurable_const continuous_abs.measurable).nullMeasurableSet)
    (fun a b hab y hy => by
      simp only [Set.mem_setOf_eq] at hy ⊢
      exact le_trans (by exact_mod_cast hab) hy)
    ⟨0, measure_ne_top _ _⟩
  have hempty : ⋂ k : ℕ, {y : ℝ | (k : ℝ) ≤ |y|} = ∅ := by
    ext y
    simp only [Set.mem_iInter, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_forall,
      not_le]
    exact exists_nat_gt |y|
  rw [hempty, measure_empty] at hT
  have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hT
  simpa [Measure.real, Function.comp_def] using this

lemma target_first (hf : IsRegularTarget f) (m : ℕ) (r : ℝ) :
    (target f (m + 1)).real {x | r ≤ |first x|} = (fLaw f).real {y : ℝ | r ≤ |y|} := by
  have : IsProbabilityMeasure (fLaw f) := fLaw_isProb_B3 hf
  have hm := measurePreserving_eval (μ := fun _ : Fin (m + 1) => fLaw f) 0
  have hs : MeasurableSet {y : ℝ | r ≤ |y|} :=
    measurableSet_le measurable_const continuous_abs.measurable
  have : {x : Fin (m + 1) → ℝ | r ≤ |first x|} = (fun x => x 0) ⁻¹' {y : ℝ | r ≤ |y|} := by
    ext x; simp [first_eq_zero]
  rw [this]
  simp only [Measure.real]
  rw [← hm.measure_preimage hs.nullMeasurableSet]
  rfl

end Roberts1997.RWM.H

open Roberts1997.RWM Roberts1997.RWM.B3 Roberts1997.RWM.H in
theorem solution (f : ℝ → ℝ) (hf : Roberts1997.RWM.IsRegularTarget f) (l : ℝ) (hl : 0 < l) :
    Tendsto (fun n : ℕ => Roberts1997.RWM.accRateN f n l) atTop
      (𝓝 (Roberts1997.RWM.accRate f l)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := (Metric.tendsto_atTop.1 (tail_small hf)) (ε / 8) (by positivity)
  have hk' := hk k le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hk'
  obtain ⟨N1, hN1⟩ := (Metric.tendsto_atTop.1 (acc_L1 hf l hl (k : ℝ))) (ε / 2) (by positivity)
  refine ⟨max N1 1, fun N hN => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by have := le_max_right N1 1; omega⟩
  haveI := target_isProb_B3 hf (m + 1)
  set S : Set (Fin (m + 1) → ℝ) := {x | |first x| < (k : ℝ)} with hSd
  have hSm : MeasurableSet S := measurableSet_lt (first_measurable _).abs measurable_const
  set G : (Fin (m + 1) → ℝ) → ℝ := fun x => ∫ y, accept f (m + 1) x y ∂(proposal (m + 1) l x)
    with hGd
  set F : (Fin (m + 1) → ℝ) → ℝ := fun x => G x - accRate f l with hFd
  have h1 := hN1 (m + 1) (le_trans (le_max_left _ _) hN)
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (setIntegral_nonneg hSm (fun x _ => abs_nonneg _))] at h1
  have hGm : Measurable G := inner_meas hf _ l
  have hGi : Integrable G (target f (m + 1)) := by
    refine (integrable_const (1 : ℝ)).mono' hGm.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    have := inner_mem hf (m + 1) l x
    rw [Real.norm_eq_abs, abs_of_nonneg this.1]; exact this.2
  have hFi : Integrable F (target f (m + 1)) := hGi.sub (integrable_const _)
  have hΦ0 := Phi_mem (-(l * Real.sqrt (fisherI f)) / 2)
  have hacc : accRate f l = 2 * Phi (-(l * Real.sqrt (fisherI f)) / 2) := rfl
  have hFb : ∀ x, |F x| ≤ 2 := by
    intro x
    have h := inner_mem hf (m + 1) l x
    simp only [hFd, hGd]
    rw [hacc, abs_le]; constructor <;> linarith [hΦ0.1, hΦ0.2]
  have hdiff : accRateN f (m + 1) l - accRate f l = ∫ x, F x ∂(target f (m + 1)) := by
    rw [integral_sub hGi (integrable_const _), integral_const, probReal_univ, one_smul]
    rfl
  have hsplit := integral_add_compl hSm hFi.abs
  have hc : ∫ x in Sᶜ, |F x| ∂(target f (m + 1)) ≤ 2 * (fLaw f).real {y : ℝ | (k : ℝ) ≤ |y|} := by
    have hSc : Sᶜ = {x : Fin (m + 1) → ℝ | (k : ℝ) ≤ |first x|} := by
      ext x; simp [hSd]
    have h3 : (target f (m + 1)).real Sᶜ = (fLaw f).real {y : ℝ | (k : ℝ) ≤ |y|} := by
      rw [hSc]; exact target_first hf m k
    have h2 : ∫ x in Sᶜ, |F x| ∂(target f (m + 1)) ≤ ∫ x in Sᶜ, (2 : ℝ) ∂(target f (m + 1)) :=
      setIntegral_mono hFi.abs.integrableOn (integrableOn_const (measure_ne_top _ _)) hFb
    rw [setIntegral_const, smul_eq_mul, h3] at h2
    linarith
  rw [Real.dist_eq, hdiff]
  calc |∫ x, F x ∂(target f (m + 1))| ≤ ∫ x, |F x| ∂(target f (m + 1)) :=
        abs_integral_le_integral_abs
    _ = ∫ x in S, |F x| ∂(target f (m + 1)) + ∫ x in Sᶜ, |F x| ∂(target f (m + 1)) :=
        hsplit.symm
    _ < ε := by linarith
