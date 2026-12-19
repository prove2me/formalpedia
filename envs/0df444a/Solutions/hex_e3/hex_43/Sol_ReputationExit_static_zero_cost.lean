-- Prove2me | solution 1 for ReputationExit.static_zero_cost
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T13:21:58.586948+00:00
-- url     : https://prove2.me/submissions/2cbeb4fc-5505-4701-8145-0f9c85f36235

import Definitions.hex_04.hex_21.Def_ReputationExit_Regime
import Theorems.hex_fb.hex_32.Thm_ReputationExit_dominance_regions
import Theorems.hex_06.hex_6f.Thm_ReputationExit_survival_chebyshev

set_option autoImplicit false

namespace ReputationExit.T6

open MeasureTheory Set

theorem gainMixed_pure' (G : RegimeGame) (ς : ℝ) {C : Set ℝ} (c : C) (π : ℝ → ℝ) (x : ℝ) :
    G.gainMixed ς (PMF.pure c) π x = G.gain ς c π x := by
  unfold RegimeGame.gainMixed
  rw [tsum_eq_single c]
  · simp
  · intro b hb
    simp [PMF.pure_apply, hb]

lemma cdf0_pos (G : RegimeGame) {ς : ℝ} (hς : 0 < ς) (hA3 : G.Assumption3 ς) (x : ℝ) :
    0 < G.condCdfTheta ς x 0 := by
  have hpos : ∀ θ, 0 < G.postDensity ς x θ := hA3.2.2.2.2.2.2.2.2.2.2.2.2.2.1 x
  have hint : Integrable (G.postDensity ς x) := by
    obtain ⟨hqc, hpc, hqpos, hppos, ⟨Bq, hBq⟩, -, -, -, hpi, -⟩ := hA3
    unfold RegimeGame.postDensity RegimeGame.postWeight
    refine (hpi.mul_bdd (c := Bq) ?_ (Filter.Eventually.of_forall (fun θ => ?_))).div_const _
    · exact (hqc.comp ((continuous_const.sub continuous_id).div_const ς)).aestronglyMeasurable
    · have h1 := hBq ⟨(x - θ) / ς, rfl⟩
      rw [Real.norm_eq_abs, abs_of_pos (hqpos _)]; exact h1
  unfold RegimeGame.condCdfTheta
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (Filter.Eventually.of_forall (fun θ => (hpos θ).le)) hint.integrableOn]
  have : Function.support (G.postDensity ς x) = univ := by
    ext t; simp only [Function.mem_support, mem_univ, iff_true]; exact (hpos t).ne'
  rw [this, univ_inter, Real.volume_Iic]; exact ENNReal.zero_lt_top

end ReputationExit.T6

namespace ReputationExit

open MeasureTheory Set

/-- **Static game at zero cost**: when the long-run player commits to `c = 0`, every Nash profile
of the dissidents attacks at every signal, the aggregate attack is `A ≡ 1`, the regime survives
exactly when `θ ≥ 1`, and the survival probability is at most `var(θ)/η²` for every
`0 < η < 1 - μ` (proof of Theorem 2, p. 36: "similarly `P_θ(0) → 0`"). -/
theorem static_zero_cost_main (G : RegimeGame) {ς : ℝ} (hς : 0 < ς) (hA3 : G.Assumption3 ς)
    {C : Set ℝ} (h0 : (0 : ℝ) ∈ C) (π : AttackProfile) (hπ : π ∈ G.nash ς (PMF.pure ⟨0, h0⟩))
    (hvar : Integrable (fun θ => (θ - G.mu) ^ 2 * G.p θ)) {η : ℝ} (hη : 0 < η)
    (hη1 : η < 1 - G.mu) :
    (∀ x, π.1 x = 1) ∧ (∀ θ, G.attackMass ς π.1 θ = 1) ∧
    G.survivalProb ς π.1 = ∫ θ in Ici 1, G.p θ ∧
    G.survivalProb ς π.1 ≤ G.variance / η ^ 2 := by
  have hall : ∀ x, π.1 x = 1 := by
    intro x
    refine (hπ x).1 ?_
    rw [T6.gainMixed_pure']
    have h := ((dominance_regions G hς hA3 π).2.2 0 (by norm_num) x).1
    have hp := T6.cdf0_pos G hς hA3 x
    simp only [add_zero, one_mul, sub_zero] at h
    exact lt_of_lt_of_le hp h
  have hA : ∀ θ, G.attackMass ς π.1 θ = 1 := by
    intro θ
    unfold RegimeGame.attackMass
    simp only [hall, one_mul]
    exact hA3.2.2.2.2.2.2.2.1
  refine ⟨hall, hA, ?_, ?_⟩
  · unfold RegimeGame.survivalProb
    simp only [hA]
    rfl
  · obtain ⟨-, -, -, hppos, -, -, -, -, hpi, hp1, -⟩ := hA3
    refine (survival_chebyshev G hpi (fun θ => (hppos θ).le) hp1 hvar hη ς π.1).2 ?_
    intro θ hθ
    rw [hA]; linarith

end ReputationExit

open ReputationExit MeasureTheory Set Filter Topology in
theorem solution (G : RegimeGame) {ς : ℝ} (hς : 0 < ς) (hA3 : G.Assumption3 ς)
    {C : Set ℝ} (h0 : (0 : ℝ) ∈ C) (π : AttackProfile) (hπ : π ∈ G.nash ς (PMF.pure ⟨0, h0⟩))
    (hvar : Integrable (fun θ => (θ - G.mu) ^ 2 * G.p θ)) {η : ℝ} (hη : 0 < η)
    (hη1 : η < 1 - G.mu) :
    (∀ x, π.1 x = 1) ∧ (∀ θ, G.attackMass ς π.1 θ = 1) ∧
    G.survivalProb ς π.1 = ∫ θ in Ici 1, G.p θ ∧
    G.survivalProb ς π.1 ≤ G.variance / η ^ 2 :=
  ReputationExit.static_zero_cost_main G hς hA3 h0 π hπ hvar hη hη1
