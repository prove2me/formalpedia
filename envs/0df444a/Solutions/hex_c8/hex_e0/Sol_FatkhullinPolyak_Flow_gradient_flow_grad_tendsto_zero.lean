-- Prove2me | solution 1 for FatkhullinPolyak.Flow.gradient_flow_grad_tendsto_zero
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T17:45:22.514502+00:00
-- url     : https://prove2.me/submissions/cad2f59f-2da9-44c7-8753-952c3cf4418c

import Theorems.hex_3c.hex_e7.Thm_FatkhullinPolyak_Flow_flow_energy_identity
import Theorems.hex_76.hex_e9.Thm_FatkhullinPolyak_Flow_flow_integral_bound
import Theorems.hex_24.hex_07.Thm_FatkhullinPolyak_Flow_grad_lipschitz_on_sublevel
import Theorems.hex_23.hex_d2.Thm_FatkhullinPolyak_Discrete_sublevel_bounded

open Matrix Filter Topology

namespace BARLib

/-- Barbalat-type lemma: `φ' = -h²`, `φ ≥ 0`, `h ≥ 0` Lipschitz on `[0,∞)` ⇒ `h → 0`. -/
theorem barbalat (φ h : ℝ → ℝ) (c : ℝ) (hc : 0 < c)
    (hd : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt φ (-(h t ^ 2)) (Set.Ici 0) t)
    (hlow : ∀ t : ℝ, 0 ≤ t → 0 ≤ φ t)
    (hlip : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → |h t - h s| ≤ c * |t - s|)
    (hnn : ∀ t : ℝ, 0 ≤ t → 0 ≤ h t) :
    Tendsto h atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set S : Set ℝ := φ '' Set.Ici 0 with hS
  have hSne : S.Nonempty := ⟨φ 0, 0, Set.mem_Ici.mpr le_rfl, rfl⟩
  have hSbdd : BddBelow S := ⟨0, by rintro _ ⟨t, ht, rfl⟩; exact hlow t ht⟩
  set l := sInf S with hl
  have hlle : ∀ t : ℝ, 0 ≤ t → l ≤ φ t := fun t ht => csInf_le hSbdd ⟨t, ht, rfl⟩
  set δ := ε / (2 * c) with hδ
  have hδpos : 0 < δ := by positivity
  set η := δ * (ε ^ 2 / 4) with hη
  have hηpos : 0 < η := by positivity
  obtain ⟨_, ⟨T0, hT0, rfl⟩, hT0lt⟩ := exists_lt_of_csInf_lt hSne (show l < l + η by linarith)
  have hT0' : (0:ℝ) ≤ T0 := hT0
  have hanti : AntitoneOn φ (Set.Ici 0) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici (0:ℝ))
    · intro t ht; exact (hd t ht).continuousWithinAt
    · intro t ht; exact (hd t (interior_subset ht)).mono interior_subset
    · intro t _; exact neg_nonpos.mpr (sq_nonneg _)
  refine ⟨T0, fun t ht => ?_⟩
  have ht0 : 0 ≤ t := le_trans hT0' ht
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hnn t ht0)]
  by_contra hcon
  push Not at hcon
  -- on [t, t+δ], h ≥ ε/2
  have hbig : ∀ s ∈ Set.Icc t (t + δ), ε ^ 2 / 4 ≤ h s ^ 2 := by
    intro s hs
    have hs0 : 0 ≤ s := le_trans ht0 hs.1
    have h1 := hlip t s ht0 hs0
    have h2 : |s - t| ≤ δ := by rw [abs_of_nonneg (by linarith [hs.1])]; linarith [hs.2]
    have h3 : c * |s - t| ≤ ε / 2 := by
      calc c * |s - t| ≤ c * δ := by gcongr
        _ = ε / 2 := by rw [hδ]; field_simp
    have h4 : ε / 2 ≤ h s := by
      have := neg_abs_le (h s - h t)
      linarith
    nlinarith
  have hψ : AntitoneOn (fun s => φ s + ε ^ 2 / 4 * s) (Set.Icc t (t + δ)) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc t (t + δ))
      (f' := fun s => -(h s ^ 2) + ε ^ 2 / 4)
    · intro s hs
      have hs0 : 0 ≤ s := le_trans ht0 hs.1
      exact (((hd s hs0).continuousWithinAt).mono (fun x (hx : x ∈ Set.Icc t (t + δ)) => (le_trans ht0 hx.1 : (0:ℝ) ≤ x))).add
        (continuousWithinAt_const.mul continuousWithinAt_id)
    · intro s hs
      rw [interior_Icc] at hs
      have hs0 : 0 ≤ s := le_trans ht0 hs.1.le
      have := ((hd s hs0).mono (fun x (hx : x ∈ Set.Ioo t (t + δ)) => (le_trans ht0 hx.1.le : (0:ℝ) ≤ x))).add
        ((hasDerivWithinAt_id s _).const_mul (ε ^ 2 / 4))
      rw [interior_Icc]; exact this.congr_deriv (by ring)
    · intro s hs
      rw [interior_Icc] at hs
      have := hbig s ⟨hs.1.le, hs.2.le⟩
      linarith
  have hkey := hψ ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith : t ≤ t + δ)
  simp only at hkey
  have hφt : φ t ≤ φ T0 := hanti (Set.mem_Ici.mpr hT0') (Set.mem_Ici.mpr ht0) ht
  have hlow2 := hlle (t + δ) (by linarith)
  nlinarith

theorem lyapX_bridge {n m r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin r) (Fin n) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (K : Matrix (Fin m) (Fin r) ℝ) :
    FatkhullinPolyak.Flow.lyapX A B C Q R K = FatkhullinPolyak.Discrete.lyapX A B C Q R K := by
  unfold FatkhullinPolyak.Flow.lyapX FatkhullinPolyak.Discrete.lyapX FatkhullinPolyak.Discrete.lyapSol
    FatkhullinPolyak.Flow.closedLoop
  have hiff : ∀ X : Matrix (Fin n) (Fin n) ℝ,
      ((A - B * K * C)ᵀ * X + X * (A - B * K * C) + Cᵀ * Kᵀ * R * K * C + Q = 0) ↔
      ((A - B * K * C).transpose * X + X * (A - B * K * C) +
        (C.transpose * K.transpose * R * K * C + Q) = 0) := by
    intro X; rw [add_assoc]
  by_cases h : ∃! X : Matrix (Fin n) (Fin n) ℝ,
      (A - B * K * C)ᵀ * X + X * (A - B * K * C) + Cᵀ * Kᵀ * R * K * C + Q = 0
  · have h' : ∃! X : Matrix (Fin n) (Fin n) ℝ, (A - B * K * C).transpose * X + X * (A - B * K * C) +
        (C.transpose * K.transpose * R * K * C + Q) = 0 := by
      obtain ⟨X, hX, hu⟩ := h
      exact ⟨X, (hiff X).1 hX, fun Y hY => hu Y ((hiff Y).2 hY)⟩
    rw [dif_pos h, dif_pos h']
    exact h.unique h.exists.choose_spec ((hiff _).2 h'.choose_spec.1)
  · have h' : ¬ ∃! X : Matrix (Fin n) (Fin n) ℝ, (A - B * K * C).transpose * X +
        X * (A - B * K * C) + (C.transpose * K.transpose * R * K * C + Q) = 0 := by
      rintro ⟨X, hX, hu⟩
      exact h ⟨X, (hiff X).2 hX, fun Y hY => hu Y ((hiff Y).1 hY)⟩
    rw [dif_neg h, dif_neg h']

end BARLib

open FatkhullinPolyak.Flow
open scoped Matrix.Norms.Frobenius

theorem BAR_frobNorm_eq_norm {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) :
    frobNorm M = ‖M‖ := by
  rw [Matrix.frobenius_norm_def]
  simp [frobNorm, Real.sqrt_eq_rpow, Real.norm_eq_abs]

theorem solution {n m r : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin r) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (Sig : Matrix (Fin n) (Fin n) ℝ)
    (hQ : Q.PosDef) (hR : R.PosDef) (hSig : Sig.PosDef) (hC : C.rank = r) (hB : B ≠ 0)
    (K₀ : Matrix (Fin m) (Fin r) ℝ) (hK₀ : K₀ ∈ stabSet A B C)
    (K : ℝ → Matrix (Fin m) (Fin r) ℝ) (hK : IsGradFlow A B C Q R Sig K₀ K) :
    Tendsto (fun t => frobNorm (grad A B C Q R Sig (K t))) atTop (𝓝 0) := by
  obtain ⟨L, hL, hLip⟩ := grad_lipschitz_on_sublevel A B C Q R Sig hQ hR hSig hC hB K₀ hK₀
  have hd := flow_energy_identity A B C Q R Sig hQ hR hSig K₀ K hK
  have hanti : AntitoneOn (fun t => cost A B C Q R Sig (K t)) (Set.Ici 0) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici (0:ℝ))
    · intro t ht; exact (hd t ht).continuousWithinAt
    · intro t ht; exact (hd t (interior_subset ht)).mono interior_subset
    · intro t _; exact neg_nonpos.mpr (sq_nonneg _)
  have hinv : ∀ t : ℝ, 0 ≤ t → K t ∈ sublevel A B C Q R Sig K₀ := by
    intro t ht
    refine ⟨(hK.2 t ht).1, ?_⟩
    have := hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
    simpa [hK.1] using this
  obtain ⟨M, hM⟩ := FatkhullinPolyak.Discrete.sublevel_bounded A B C Q R Sig hQ hR hSig hC hB K₀ hK₀
  have hcost : ∀ K' : Matrix (Fin m) (Fin r) ℝ,
      cost A B C Q R Sig K' = FatkhullinPolyak.Discrete.lqrCost A B C Q R Sig K' := by
    intro K'; unfold cost FatkhullinPolyak.Discrete.lqrCost; rw [BARLib.lyapX_bridge]
  have hbd : ∀ K' ∈ sublevel A B C Q R Sig K₀, ‖K'‖ ≤ M := by
    intro K' hK'
    have h := hM K' ⟨hK'.1, by rw [← hcost, ← hcost]; exact hK'.2⟩
    rw [← BAR_frobNorm_eq_norm]; exact h
  have hK₀S : K₀ ∈ sublevel A B C Q R Sig K₀ := ⟨hK₀, le_rfl⟩
  set G := ‖grad A B C Q R Sig K₀‖ + L * (M + ‖K₀‖) with hG
  have hGb : ∀ K' ∈ sublevel A B C Q R Sig K₀, ‖grad A B C Q R Sig K'‖ ≤ G := by
    intro K' hK'
    have h1 := hLip K' hK' K₀ hK₀S
    rw [BAR_frobNorm_eq_norm, BAR_frobNorm_eq_norm] at h1
    have h2 : ‖K' - K₀‖ ≤ M + ‖K₀‖ := le_trans (norm_sub_le _ _) (by linarith [hbd K' hK'])
    have h3 := norm_le_insert' (grad A B C Q R Sig K') (grad A B C Q R Sig K₀)
    have := mul_le_mul_of_nonneg_left h2 hL.le
    linarith
  have hGnn : 0 ≤ G := le_trans (norm_nonneg _) (hGb K₀ hK₀S)
  -- K is G-Lipschitz on [0,∞)
  have hderiv : ∀ t ∈ Set.Ici (0:ℝ), HasDerivWithinAt K (-(grad A B C Q R Sig (K t))) (Set.Ici 0) t := by
    intro t ht
    exact hasDerivWithinAt_pi.mpr (fun i => hasDerivWithinAt_pi.mpr ((hK.2 t ht).2 i))
  have hKlip : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → ‖K t - K s‖ ≤ G * |t - s| := by
    intro s t hs ht
    have := (convex_Ici (0:ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv
      (fun x hx => by rw [norm_neg]; exact hGb _ (hinv x hx)) (Set.mem_Ici.mpr hs) (Set.mem_Ici.mpr ht)
    simpa [Real.norm_eq_abs] using this
  set h : ℝ → ℝ := fun t => ‖grad A B C Q R Sig (K t)‖ with hh
  have hfun : (fun t => frobNorm (grad A B C Q R Sig (K t))) = h := by
    funext t; exact BAR_frobNorm_eq_norm _
  rw [hfun]
  apply BARLib.barbalat (fun t => cost A B C Q R Sig (K t)) h (L * G + 1) (by positivity)
  · intro t ht
    have := hd t ht
    simpa [hh, BAR_frobNorm_eq_norm] using this
  · intro t ht
    have := (flow_integral_bound A B C Q R Sig hQ hR hSig K₀ K hK t ht).1
    linarith
  · intro s t hs ht
    have h1 := hLip (K t) (hinv t ht) (K s) (hinv s hs)
    rw [BAR_frobNorm_eq_norm, BAR_frobNorm_eq_norm] at h1
    have h2 := abs_norm_sub_norm_le (grad A B C Q R Sig (K t)) (grad A B C Q R Sig (K s))
    have h3 := mul_le_mul_of_nonneg_left (hKlip s t hs ht) hL.le
    have h4 : L * (G * |t - s|) ≤ (L * G + 1) * |t - s| := by
      nlinarith [abs_nonneg (t - s)]
    simp only [hh]
    linarith
  · intro t _; exact norm_nonneg _
