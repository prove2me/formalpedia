-- Prove2me | solution 2 for OfflineStochMatch.Attenuation.side_lc_two_core
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T16:12:57.285413+00:00
-- url     : https://prove2.me/submissions/36088194-7faa-4a40-a759-dac0aef3dff2
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Theorems.hex_78.hex_fe.Thm_OfflineStochMatch_Attenuation_side_lc_two_step

namespace OfflineStochMatch.Attenuation.StepProof

open intervalIntegral

lemma prod_ftc {ι : Type} [DecidableEq ι] (D : Finset ι) (a : ι → ℝ) :
    1 - ∏ g ∈ D, (1 - a g) = ∑ f ∈ D, a f * ∫ v in (0:ℝ)..1, ∏ g ∈ D.erase f, (1 - v * a g) := by
  have hd : ∀ x ∈ Set.uIcc (0:ℝ) 1, HasDerivAt (fun v : ℝ => -∏ g ∈ D, (1 - v * a g))
      (∑ f ∈ D, a f * ∏ g ∈ D.erase f, (1 - x * a g)) x := by
    intro x _
    have h := HasDerivAt.fun_finsetProd (u := D) (f := fun g v => 1 - v * a g) (f' := fun g => -a g)
      (x := x) (fun g _ => by simpa using ((hasDerivAt_id' x).mul_const (a g)).const_sub 1)
    refine h.neg.congr_deriv ?_
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro f _; simp only [smul_eq_mul]; ring
  have hi : IntervalIntegrable (fun x : ℝ => ∑ f ∈ D, a f * ∏ g ∈ D.erase f, (1 - x * a g))
      MeasureTheory.volume 0 1 := by apply Continuous.intervalIntegrable; fun_prop
  have := integral_eq_sub_of_hasDerivAt hd hi
  rw [intervalIntegral.integral_finsetSum] at this
  · simp only [intervalIntegral.integral_const_mul] at this
    rw [this]; simp; ring
  · intro f _; apply Continuous.intervalIntegrable; fun_prop

/-- Integrand of the mixed configuration: finite edges `D` plus a Poisson cloud of
κ-mass `Kc` and r-mass `Rc`. -/
noncomputable def F {ι : Type} [DecidableEq ι] (D : Finset ι) (a p : ι → ℝ) (Kc Rc v : ℝ) : ℝ :=
  Real.exp (-(v * Kc)) *
    ((∑ f ∈ D, (1 - p f) * a f * ∏ g ∈ D.erase f, (1 - v * a g)) + Rc * ∏ g ∈ D, (1 - v * a g))

noncomputable def corr {ι : Type} (a p : ι → ℝ) (K Θ c : ℝ) (f : ι) : ℝ :=
  (a f / (1 - p f * a f / 2) - a f) *
            (∫ v in (0 : ℝ)..1, Real.exp (-(v * K)) * (1 + v * Θ))
          - (a f / (1 - p f * a f / 2) - a f * (1 - a f) / (1 - p f * a f / 2) ^ 2) *
            ((∫ v in (0 : ℝ)..1, v * Real.exp (-(v * K)) * (1 + v * Θ))
              - c * (1 - p f) * (∫ v in (0 : ℝ)..1, v * Real.exp (-(v * K))))

noncomputable def M {ι : Type} [DecidableEq ι] (D : Finset ι) (a p : ι → ℝ) (Kc Rc K Θ c : ℝ) : ℝ :=
  (∫ v in (0:ℝ)..1, F D a p Kc Rc v) - Θ * (∫ v in (0 : ℝ)..1, Real.exp (-(v * K)))
    + ∑ f ∈ D, corr a p K Θ c f

lemma F_cont {ι : Type} [DecidableEq ι] (D : Finset ι) (a p : ι → ℝ) (Kc Rc : ℝ) :
    Continuous (fun v => F D a p Kc Rc v) := by
  unfold F; fun_prop

lemma F_diff {ι : Type} [DecidableEq ι] (D : Finset ι) (a p : ι → ℝ) (f : ι) (hf : f ∈ D)
    (Kc Rc v : ℝ) :
    F D a p Kc Rc v - F (D.erase f) a p (Kc + a f / (1 - p f * a f / 2))
        (Rc + (1 - p f) * (a f / (1 - p f * a f / 2))) v
      = Real.exp (-(v * Kc)) *
          ((∏ g ∈ D.erase f, (1 - v * a g)) *
              ((1 - p f) * (a f - a f / (1 - p f * a f / 2) *
                  Real.exp (-(v * (a f / (1 - p f * a f / 2)))))
                + Rc * (1 - v * a f - Real.exp (-(v * (a f / (1 - p f * a f / 2))))))
            + (∑ g ∈ D.erase f, (1 - p g) * a g * ∏ h ∈ (D.erase f).erase g, (1 - v * a h)) *
              (1 - v * a f - Real.exp (-(v * (a f / (1 - p f * a f / 2)))))) := by
  unfold F
  set κ := a f / (1 - p f * a f / 2)
  set S := ∑ g ∈ D.erase f, (1 - p g) * a g * ∏ h ∈ (D.erase f).erase g, (1 - v * a h)
  set P := ∏ g ∈ D.erase f, (1 - v * a g)
  have hsum : ∑ g ∈ D, (1 - p g) * a g * ∏ h ∈ D.erase g, (1 - v * a h)
      = (1 - p f) * a f * P + (1 - v * a f) * S := by
    rw [← Finset.add_sum_erase D _ hf, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro g hg
    have hgf : g ≠ f := Finset.ne_of_mem_erase hg
    have hmem : f ∈ D.erase g := Finset.mem_erase.2 ⟨fun h => hgf h.symm, hf⟩
    rw [← Finset.mul_prod_erase (D.erase g) _ hmem, Finset.erase_right_comm]
    ring
  have hprod : ∏ g ∈ D, (1 - v * a g) = (1 - v * a f) * P := (Finset.mul_prod_erase D _ hf).symm
  have hexp : Real.exp (-(v * (Kc + κ))) = Real.exp (-(v * Kc)) * Real.exp (-(v * κ)) := by
    rw [← Real.exp_add]; ring_nf
  rw [hsum, hprod, hexp]
  ring

lemma M_diff {ι : Type} [DecidableEq ι] (D : Finset ι) (a p : ι → ℝ) (f : ι) (hf : f ∈ D)
    (Kc Rc K Θ c : ℝ) :
    M D a p Kc Rc K Θ c - M (D.erase f) a p (Kc + a f / (1 - p f * a f / 2))
        (Rc + (1 - p f) * (a f / (1 - p f * a f / 2))) K Θ c
      = (∫ v in (0 : ℝ)..1, Real.exp (-(v * Kc)) *
          ((∏ g ∈ D.erase f, (1 - v * a g)) *
              ((1 - p f) * (a f - a f / (1 - p f * a f / 2) *
                  Real.exp (-(v * (a f / (1 - p f * a f / 2)))))
                + Rc * (1 - v * a f - Real.exp (-(v * (a f / (1 - p f * a f / 2))))))
            + (∑ g ∈ D.erase f, (1 - p g) * a g * ∏ h ∈ (D.erase f).erase g, (1 - v * a h)) *
              (1 - v * a f - Real.exp (-(v * (a f / (1 - p f * a f / 2)))))))
        + corr a p K Θ c f := by
  unfold M
  rw [← Finset.add_sum_erase D _ hf]
  have hI := intervalIntegral.integral_sub (μ := MeasureTheory.volume) (a := 0) (b := 1)
    ((F_cont D a p Kc Rc).intervalIntegrable 0 1)
    ((F_cont (D.erase f) a p (Kc + a f / (1 - p f * a f / 2))
        (Rc + (1 - p f) * (a f / (1 - p f * a f / 2)))).intervalIntegrable 0 1)
  have hc : (∫ v in (0:ℝ)..1, F D a p Kc Rc v - F (D.erase f) a p (Kc + a f / (1 - p f * a f / 2))
        (Rc + (1 - p f) * (a f / (1 - p f * a f / 2))) v) = _ :=
    intervalIntegral.integral_congr (fun v _ => F_diff D a p f hf Kc Rc v)
  rw [hI] at hc
  rw [← hc]
  ring


lemma kap_facts (a p : ℝ) (hp : 0 ≤ p ∧ p ≤ 1) (ha : 0 ≤ a ∧ a ≤ Real.exp (-(p / 2))) :
    0 < 1 - p * a / 2 ∧ 0 ≤ a / (1 - p * a / 2) := by
  have h1 : Real.exp (-(p / 2)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hq : 0 < 1 - p * a / 2 := by nlinarith
  exact ⟨hq, div_nonneg ha.1 hq.le⟩

lemma induct {ι : Type} [DecidableEq ι] (a p : ι → ℝ) (R c K Θ : ℝ)
    (hc : c = if R ≤ 1 then 1 else 1 / R) (hΘ : Θ = c * R) (hRlow : R ≤ 3 / 2) :
    ∀ n : ℕ, ∀ D : Finset ι, D.card = n → ∀ Kc Rc : ℝ,
      (∀ g ∈ D, 0 ≤ p g ∧ p g ≤ 1) → (∀ g ∈ D, 0 ≤ a g ∧ a g ≤ Real.exp (-(p g / 2))) →
      0 ≤ Rc → Rc ≤ Kc →
      R = ∑ g ∈ D, (1 - p g) * (a g / (1 - p g * a g / 2)) + Rc →
      K = ∑ g ∈ D, a g / (1 - p g * a g / 2) + Kc →
      ∑ g ∈ D, p g * (a g / (1 - p g * a g / 2)) + (Kc - Rc) + (1 - c) * R ≤ 1 →
      (1 - c) * Rc * (∫ v in (0 : ℝ)..1, Real.exp (-(v * K))) ≤ M D a p Kc Rc K Θ c := by
  intro n
  induction n with
  | zero =>
    intro D hD Kc Rc _ _ _ _ hR hK _
    rw [Finset.card_eq_zero] at hD
    subst hD
    simp only [Finset.sum_empty, zero_add] at hR hK
    have : (∫ v in (0:ℝ)..1, F ∅ a p Kc Rc v) = Rc * ∫ v in (0:ℝ)..1, Real.exp (-(v * Kc)) := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro v _
      simp [F]; ring
    unfold M
    rw [this, hΘ, ← hK, ← hR, Finset.sum_empty]
    apply le_of_eq; ring
  | succ n ih =>
    intro D hD Kc Rc hp ha hRc hRcK hR hK hbud
    have hne : D.Nonempty := by rw [← Finset.card_pos, hD]; omega
    obtain ⟨f, hf, hmax⟩ := Finset.exists_max_image D a hne
    obtain ⟨hq, hk⟩ := kap_facts (a f) (p f) (hp f hf) (ha f hf)
    set κ := a f / (1 - p f * a f / 2) with hκ
    have hpf := hp f hf
    have hrk : 0 ≤ (1 - p f) * κ := mul_nonneg (by linarith) hk
    have hpk : 0 ≤ p f * κ := mul_nonneg hpf.1 hk
    have hsR := Finset.add_sum_erase D (fun g => (1 - p g) * (a g / (1 - p g * a g / 2))) hf
    have hsK := Finset.add_sum_erase D (fun g => a g / (1 - p g * a g / 2)) hf
    have hsP := Finset.add_sum_erase D (fun g => p g * (a g / (1 - p g * a g / 2))) hf
    have hIH := ih (D.erase f) (by rw [Finset.card_erase_of_mem hf, hD]; rfl) (Kc + κ)
      (Rc + (1 - p f) * κ) (fun g hg => hp g (Finset.mem_of_mem_erase hg))
      (fun g hg => ha g (Finset.mem_of_mem_erase hg)) (by linarith) (by nlinarith)
      (by rw [hR, ← hsR]; ring) (by rw [hK, ← hsK]; ring)
      (by rw [← hsP] at hbud; nlinarith)
    have hst := side_lc_two_step D a p f hf hp ha hmax Kc Rc R c K Θ hRc hRcK hR hc hK hΘ hbud hRlow
    have hdiff := M_diff D a p f hf Kc Rc K Θ c
    unfold corr at hdiff
    nlinarith

end OfflineStochMatch.Attenuation.StepProof

open OfflineStochMatch.Attenuation OfflineStochMatch.Attenuation.StepProof in
theorem solution {ι : Type} [DecidableEq ι] (D : Finset ι) (a p : ι → ℝ)
    (hp : ∀ f ∈ D, 0 ≤ p f ∧ p f ≤ 1)
    (ha : ∀ f ∈ D, 0 ≤ a f ∧ a f ≤ Real.exp (-(p f / 2)))
    (R c K Θ : ℝ)
    (hR : R = ∑ f ∈ D, (1 - p f) * (a f / (1 - p f * a f / 2)))
    (hc : c = if R ≤ 1 then 1 else 1 / R)
    (hK : K = ∑ f ∈ D, a f / (1 - p f * a f / 2))
    (hΘ : Θ = c * R)
    (hbud : ∑ f ∈ D, p f * (a f / (1 - p f * a f / 2)) + (1 - c) * R ≤ 1)
    (hRlow : R ≤ 3 / 2) :
    0 ≤ 1 - ∏ g ∈ D, (1 - a g)
      - (∑ f ∈ D, p f * a f * ∫ v in (0 : ℝ)..1, ∏ g ∈ D.erase f, (1 - v * a g))
      - Θ * (∫ v in (0 : ℝ)..1, Real.exp (-(v * K)))
      + ∑ f ∈ D, ((a f / (1 - p f * a f / 2) - a f) *
            (∫ v in (0 : ℝ)..1, Real.exp (-(v * K)) * (1 + v * Θ))
          - (a f / (1 - p f * a f / 2) - a f * (1 - a f) / (1 - p f * a f / 2) ^ 2) *
            ((∫ v in (0 : ℝ)..1, v * Real.exp (-(v * K)) * (1 + v * Θ))
              - c * (1 - p f) * (∫ v in (0 : ℝ)..1, v * Real.exp (-(v * K))))) := by
  have h := induct a p R c K Θ hc hΘ hRlow D.card D rfl 0 0 hp ha le_rfl le_rfl
    (by rw [hR]; ring) (by rw [hK]; ring) (by linarith)
  have hF : (∫ v in (0:ℝ)..1, F D a p 0 0 v)
      = ∑ f ∈ D, (1 - p f) * a f * ∫ v in (0 : ℝ)..1, ∏ g ∈ D.erase f, (1 - v * a g) := by
    have hfun : (fun v => F D a p 0 0 v)
        = fun v => ∑ f ∈ D, (1 - p f) * a f * ∏ g ∈ D.erase f, (1 - v * a g) := by
      funext v; simp [F]
    rw [hfun, intervalIntegral.integral_finsetSum]
    · simp_rw [intervalIntegral.integral_const_mul]
    · intro f _; apply Continuous.intervalIntegrable; fun_prop
  have hP := prod_ftc D a
  have hsplit : ∑ f ∈ D, (1 - p f) * a f * ∫ v in (0 : ℝ)..1, ∏ g ∈ D.erase f, (1 - v * a g)
      = (∑ f ∈ D, a f * ∫ v in (0 : ℝ)..1, ∏ g ∈ D.erase f, (1 - v * a g))
        - ∑ f ∈ D, p f * a f * ∫ v in (0 : ℝ)..1, ∏ g ∈ D.erase f, (1 - v * a g) := by
    rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro f _; ring
  unfold M corr at h
  rw [hF, hsplit, ← hP] at h
  linarith
