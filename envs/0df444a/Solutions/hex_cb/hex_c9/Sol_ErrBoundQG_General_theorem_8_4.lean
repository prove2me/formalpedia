-- Prove2me | solution 1 for ErrBoundQG.General.theorem_8_4
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T00:25:30.305901+00:00
-- url     : https://prove2.me/submissions/14c08ec9-4b38-4c3d-a3a9-dd346341d59b

import Mathlib
import Definitions.hex_69.hex_c2.Def_ErrBoundQG_General_Setting

open scoped InnerProductSpace
open Filter Topology
open ErrBoundQG.General

lemma key84 {n m : ℕ} (G : ErrBoundQG.ProxLin.En n → Set (ErrBoundQG.ProxLin.En m))
    (hG : IsClosed {p : ErrBoundQG.ProxLin.En n × ErrBoundQG.ProxLin.En m | p.2 ∈ G p.1})
    (l : ℝ) (hl : 0 < l) (X0 : Set (ErrBoundQG.ProxLin.En n)) (Y0 : Set (ErrBoundQG.ProxLin.En m))
    (hreg : ∀ x ∈ X0, ∀ y ∈ Y0, ∀ v ∈ G x,
      (setInv G y).Nonempty ∧ Metric.infDist x (setInv G y) ≤ l * ‖y - v‖)
    (A : ErrBoundQG.ProxLin.En n →L[ℝ] ErrBoundQG.ProxLin.En m) (b y : ErrBoundQG.ProxLin.En m)
    (hA : ‖A‖ * l ≤ 1 / 4) (x0 : ErrBoundQG.ProxLin.En n) (w0 : ErrBoundQG.ProxLin.En m)
    (hw0 : w0 ∈ G x0)
    (hK : ∀ z, ‖z - x0‖ ≤ 2 * l * ‖w0 + A x0 + b - y‖ → z ∈ X0 ∧ y - A z - b ∈ Y0) :
    ∃ z, y - A z - b ∈ G z ∧ ‖x0 - z‖ ≤ 2 * l * ‖w0 + A x0 + b - y‖ := by
  set ρ0 := ‖w0 + A x0 + b - y‖ with hρ0
  let Ψ : ErrBoundQG.ProxLin.En n × ErrBoundQG.ProxLin.En m → ℝ :=
    fun p => ‖p.2 + A p.1 + b - y‖ + ‖p.1 - x0‖ / (2 * l)
  have hΨc : Continuous Ψ := by fun_prop
  let K := {p : ErrBoundQG.ProxLin.En n × ErrBoundQG.ProxLin.En m | p.2 ∈ G p.1} ∩ {p | Ψ p ≤ ρ0}
  have hKc : IsClosed K := hG.inter (isClosed_le hΨc continuous_const)
  have hzb : ∀ p ∈ K, ‖p.1 - x0‖ ≤ 2 * l * ρ0 := by
    intro p hp
    have h1 : Ψ p ≤ ρ0 := hp.2
    have h2 : 0 ≤ ‖p.2 + A p.1 + b - y‖ := norm_nonneg _
    have h3 : ‖p.1 - x0‖ / (2 * l) ≤ ρ0 := by simp only [Ψ] at h1; linarith
    rw [div_le_iff₀ (by positivity)] at h3; linarith
  have hKsub : K ⊆ Metric.closedBall x0 (2 * l * ρ0) ×ˢ
      Metric.closedBall (y - b - A x0) (ρ0 + ‖A‖ * (2 * l * ρ0)) := by
    intro p hp
    refine ⟨?_, ?_⟩
    · simpa [dist_eq_norm] using hzb p hp
    · have h1 : Ψ p ≤ ρ0 := hp.2
      have h3 : 0 ≤ ‖p.1 - x0‖ / (2 * l) := by positivity
      have h4 : ‖p.2 + A p.1 + b - y‖ ≤ ρ0 := by simp only [Ψ] at h1; linarith
      have h5 : ‖A (p.1 - x0)‖ ≤ ‖A‖ * (2 * l * ρ0) :=
        (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hzb p hp) (norm_nonneg _))
      rw [Metric.mem_closedBall, dist_eq_norm]
      have : p.2 - (y - b - A x0) = (p.2 + A p.1 + b - y) - A (p.1 - x0) := by
        rw [map_sub]; abel
      rw [this]
      exact (norm_sub_le _ _).trans (by linarith)
  have hKcpt : IsCompact K :=
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).of_isClosed_subset hKc hKsub
  have hx0K : (x0, w0) ∈ K := ⟨hw0, by simp [Ψ, hρ0]⟩
  obtain ⟨p, hpK, hpmin⟩ := hKcpt.exists_isMinOn ⟨_, hx0K⟩ hΨc.continuousOn
  have hpz := hzb p hpK
  by_cases hρ : ‖p.2 + A p.1 + b - y‖ = 0
  · refine ⟨p.1, ?_, by rw [norm_sub_rev]; exact hpz⟩
    have : p.2 = y - A p.1 - b := by
      have := norm_eq_zero.mp hρ
      rw [← sub_eq_zero]; rw [← this]; abel
    rw [← this]; exact hpK.1
  · exfalso
    have hρpos : 0 < ‖p.2 + A p.1 + b - y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hρ)
    obtain ⟨hX, hY⟩ := hK p.1 hpz
    obtain ⟨hne, hdist⟩ := hreg p.1 hX (y - A p.1 - b) hY p.2 hpK.1
    have hcl : IsClosed (setInv G (y - A p.1 - b)) := by
      have : setInv G (y - A p.1 - b) =
          (fun z => (z, y - A p.1 - b)) ⁻¹' {p : ErrBoundQG.ProxLin.En n × ErrBoundQG.ProxLin.En m | p.2 ∈ G p.1} := by
        ext z; simp [setInv]
      rw [this]; exact hG.preimage (by fun_prop)
    obtain ⟨z', hz'S, hz'd⟩ := hcl.exists_infDist_eq_dist hne p.1
    set ρs := ‖p.2 + A p.1 + b - y‖ with hρs
    have heq : ‖y - A p.1 - b - p.2‖ = ρs := by
      rw [hρs, ← norm_neg]; congr 1; abel
    have hz'1 : ‖z' - p.1‖ ≤ l * ρs := by
      rw [← heq, norm_sub_rev, ← dist_eq_norm, ← hz'd]; exact hdist
    -- new residual
    have hres : ‖(y - A p.1 - b) + A z' + b - y‖ ≤ ρs / 4 := by
      have : (y - A p.1 - b) + A z' + b - y = A (z' - p.1) := by rw [map_sub]; abel
      rw [this]
      calc ‖A (z' - p.1)‖ ≤ ‖A‖ * ‖z' - p.1‖ := A.le_opNorm _
        _ ≤ ‖A‖ * (l * ρs) := mul_le_mul_of_nonneg_left hz'1 (norm_nonneg _)
        _ = (‖A‖ * l) * ρs := by ring
        _ ≤ (1/4) * ρs := mul_le_mul_of_nonneg_right hA hρpos.le
        _ = ρs / 4 := by ring
    have hdz : ‖z' - x0‖ ≤ ‖p.1 - x0‖ + l * ρs := by
      have : z' - x0 = (z' - p.1) + (p.1 - x0) := by abel
      rw [this]; exact (norm_add_le _ _).trans (by linarith)
    have hΨ' : Ψ (z', y - A p.1 - b) ≤ Ψ p - ρs / 4 := by
      simp only [Ψ]
      have : ‖z' - x0‖ / (2 * l) ≤ (‖p.1 - x0‖ + l * ρs) / (2 * l) :=
        div_le_div_of_nonneg_right hdz (by positivity)
      have h2 : (‖p.1 - x0‖ + l * ρs) / (2 * l) = ‖p.1 - x0‖ / (2 * l) + ρs / 2 := by
        field_simp
      rw [← hρs]; linarith
    have hpΨ : Ψ p ≤ ρ0 := hpK.2
    have hmem : (z', y - A p.1 - b) ∈ K := ⟨hz'S, by show Ψ _ ≤ ρ0; linarith⟩
    have h9 : Ψ p ≤ Ψ (z', y - A p.1 - b) := hpmin hmem
    linarith

theorem solution {n m : ℕ} (G : ErrBoundQG.ProxLin.En n → Set (ErrBoundQG.ProxLin.En m))
    (hG : IsClosed {p : ErrBoundQG.ProxLin.En n × ErrBoundQG.ProxLin.En m | p.2 ∈ G p.1})
    (xbar : ErrBoundQG.ProxLin.En n) (ybar : ErrBoundQG.ProxLin.En m) (hreg : ∃ l : ℝ, IsMetricRegularAround G xbar ybar l) :
    ∃ ε γ : ℝ, 0 < ε ∧ 0 < γ ∧ ∃ X ∈ 𝓝 xbar, ∃ Y ∈ 𝓝 ybar,
      ∀ (A : ErrBoundQG.ProxLin.En n →L[ℝ] ErrBoundQG.ProxLin.En m) (b : ErrBoundQG.ProxLin.En m), ‖A‖ < ε →
        ∀ x ∈ X, ∀ u ∈ Y, ∀ v ∈ affPert G A b x,
          (setInv (affPert G A b) ((A xbar + b) + u)).Nonempty ∧
            Metric.infDist x (setInv (affPert G A b) ((A xbar + b) + u)) ≤
              γ * ‖((A xbar + b) + u) - v‖ := by
  obtain ⟨l, hyb, hl, X0, hX0, Y0, hY0, hr⟩ := hreg
  obtain ⟨r1, hr1, hb1⟩ := Metric.mem_nhds_iff.mp hX0
  obtain ⟨r2, hr2, hb2⟩ := Metric.mem_nhds_iff.mp hY0
  set R0 := min r1 r2 with hR0
  have hR0pos : 0 < R0 := lt_min hr1 hr2
  have hbX : Metric.ball xbar R0 ⊆ X0 := (Metric.ball_subset_ball (min_le_left _ _)).trans hb1
  have hbY : Metric.ball ybar R0 ⊆ Y0 := (Metric.ball_subset_ball (min_le_right _ _)).trans hb2
  set δ := R0 / (8 * l) with hδ
  have hδpos : 0 < δ := by positivity
  have h2lδ : 2 * l * δ = R0 / 4 := by rw [hδ]; field_simp; ring
  refine ⟨min (1 / (4 * l)) 1, 4 * l, lt_min (by positivity) one_pos, by positivity,
    Metric.ball xbar (R0 / 4), Metric.ball_mem_nhds _ (by positivity),
    Metric.ball ybar (min (R0 / 4) δ), Metric.ball_mem_nhds _ (lt_min (by positivity) hδpos), ?_⟩
  intro A b hA x hx u hu v hv
  have hA1 : ‖A‖ < 1 := lt_of_lt_of_le hA (min_le_right _ _)
  have hAl : ‖A‖ * l ≤ 1 / 4 := by
    have : ‖A‖ < 1 / (4 * l) := lt_of_lt_of_le hA (min_le_left _ _)
    rw [lt_div_iff₀ (by positivity)] at this; nlinarith
  rw [Metric.mem_ball, dist_eq_norm] at hx hu
  have hu1 : ‖u - ybar‖ < R0 / 4 := lt_of_lt_of_le hu (min_le_left _ _)
  have hu2 : ‖u - ybar‖ < δ := lt_of_lt_of_le hu (min_le_right _ _)
  set y := A xbar + b + u with hy
  have claim : ∀ x0 w0, w0 ∈ G x0 → ‖x0 - xbar‖ ≤ R0 / 4 → ‖w0 + A x0 + b - y‖ ≤ δ →
      ∃ z, y - A z - b ∈ G z ∧ ‖x0 - z‖ ≤ 2 * l * ‖w0 + A x0 + b - y‖ := by
    intro x0 w0 hw0 hx0 hρ0
    refine key84 G hG l hl X0 Y0 (fun x hx y hy v hv => hr x hx y hy v hv) A b y hAl x0 w0 hw0 ?_
    intro z hz
    have hz' : ‖z - x0‖ ≤ R0 / 4 := by
      rw [← h2lδ]; exact hz.trans (mul_le_mul_of_nonneg_left hρ0 (by positivity))
    have hzx : ‖z - xbar‖ ≤ R0 / 2 := by
      have : z - xbar = (z - x0) + (x0 - xbar) := by abel
      rw [this]; exact (norm_add_le _ _).trans (by linarith)
    refine ⟨hbX ?_, hbY ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm]; linarith
    · rw [Metric.mem_ball, dist_eq_norm]
      have : y - A z - b - ybar = (u - ybar) + A (xbar - z) := by rw [hy, map_sub]; abel
      rw [this]
      have h1 : ‖A (xbar - z)‖ ≤ ‖A‖ * ‖xbar - z‖ := A.le_opNorm _
      have h2 : ‖A‖ * ‖xbar - z‖ ≤ 1 * (R0 / 2) := by
        rw [norm_sub_rev]; exact mul_le_mul hA1.le hzx (norm_nonneg _) zero_le_one
      exact (norm_add_le _ _).trans_lt (by linarith)
  have hsol : ∀ z, y - A z - b ∈ G z → z ∈ setInv (affPert G A b) y := by
    intro z hz
    exact ⟨y - A z - b, hz, by abel⟩
  obtain ⟨v', hv'G, rfl⟩ := hv
  have hρeq : ‖y - (v' + (A x + b))‖ = ‖v' + A x + b - y‖ := by
    rw [← norm_neg]; congr 1; abel
  rw [hρeq]
  by_cases hcase : ‖v' + A x + b - y‖ ≤ δ
  · obtain ⟨z, hzG, hz⟩ := claim x v' hv'G hx.le hcase
    refine ⟨⟨z, hsol z hzG⟩, ?_⟩
    calc Metric.infDist x (setInv (affPert G A b) y) ≤ dist x z :=
          Metric.infDist_le_dist_of_mem (hsol z hzG)
      _ = ‖x - z‖ := dist_eq_norm _ _
      _ ≤ 2 * l * ‖v' + A x + b - y‖ := hz
      _ ≤ 4 * l * ‖v' + A x + b - y‖ := by
          have := norm_nonneg (v' + A x + b - y); nlinarith
  · push_neg at hcase
    have hres : ‖ybar + A xbar + b - y‖ = ‖u - ybar‖ := by
      rw [← norm_neg]; congr 1; rw [hy]; abel
    obtain ⟨z, hzG, hz⟩ := claim xbar ybar hyb (by simp; positivity) (by rw [hres]; exact hu2.le)
    refine ⟨⟨z, hsol z hzG⟩, ?_⟩
    have hz2 : ‖xbar - z‖ ≤ R0 / 4 := by
      rw [← h2lδ]; rw [hres] at hz
      exact hz.trans (mul_le_mul_of_nonneg_left hu2.le (by positivity))
    calc Metric.infDist x (setInv (affPert G A b) y) ≤ dist x z :=
          Metric.infDist_le_dist_of_mem (hsol z hzG)
      _ = ‖(x - xbar) + (xbar - z)‖ := by rw [dist_eq_norm]; congr 1; abel
      _ ≤ ‖x - xbar‖ + ‖xbar - z‖ := norm_add_le _ _
      _ ≤ 4 * l * δ := by
          have : 4 * l * δ = R0 / 2 := by rw [hδ]; field_simp; ring
          rw [this]; linarith
      _ ≤ 4 * l * ‖v' + A x + b - y‖ := by
          apply mul_le_mul_of_nonneg_left hcase.le; positivity
