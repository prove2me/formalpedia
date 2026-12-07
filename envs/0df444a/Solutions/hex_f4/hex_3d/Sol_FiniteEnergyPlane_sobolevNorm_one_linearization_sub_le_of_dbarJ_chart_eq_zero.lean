-- Prove2me | solution 1 for FiniteEnergyPlane.sobolevNorm_one_linearization_sub_le_of_dbarJ_chart_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-07T18:05:06.624078+00:00
-- url     : https://prove2.me/submissions/b6e006c6-e9d1-4582-8b12-deb511cc8eed

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Definitions.hex_7d.hex_77.Def_DbarRegularity_Setting
import Mathlib
import Theorems.hex_86.hex_a6.Thm_DbarRegularity_sobolevNorm_congr_of_eqOn
import Theorems.hex_c6.hex_0f.Thm_DbarRegularity_exists_jet_bounds_of_sobolevNorm_two
import Theorems.hex_42.hex_3e.Thm_DbarRegularity_sobolevNorm_one_superposition_remainder_le
import Theorems.hex_81.hex_dc.Thm_JHolomorphic_deriv_dbarJ_eq_fderiv_chart
import Theorems.hex_4d.hex_c3.Thm_FiniteEnergyPlane_exists_chart_dbar_iteratedFDeriv_le
import Theorems.hex_b9.hex_06.Thm_FiniteEnergyPlane_jtilde_isAlmostComplexOn



namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Chain rule for `∂̄_J` of a section in a chart. -/
theorem k2d_chain (r : ℝ) (Φ : ℂ × V 1 → V 1)
    (hΦ : ContDiffOn ℝ ∞ Φ (closedBall (0 : ℂ) 1 ×ˢ ball (0 : V 1) r))
    (J' : V 1 → V 1 →L[ℝ] V 1) (ξ : ℂ → V 1) (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1)
    (hξ : DifferentiableAt ℝ ξ z) (hξr : ξ z ∈ ball (0 : V 1) r) :
    JHolomorphic.dbarJ J' (fun w => Φ (w, ξ w)) z =
      fderiv ℝ Φ (z, ξ z) (1, fderiv ℝ ξ z 1) +
        J' (Φ (z, ξ z)) (fderiv ℝ Φ (z, ξ z) (Complex.I, fderiv ℝ ξ z Complex.I)) := by
  have hopen : IsOpen (ball (0 : ℂ) 1 ×ˢ ball (0 : V 1) r) := isOpen_ball.prod isOpen_ball
  have hmem : (z, ξ z) ∈ ball (0 : ℂ) 1 ×ˢ ball (0 : V 1) r := ⟨hz, hξr⟩
  have hdiff : DifferentiableAt ℝ Φ (z, ξ z) :=
    ((hΦ.mono (Set.prod_mono ball_subset_closedBall le_rfl)).contDiffAt
      (hopen.mem_nhds hmem)).differentiableAt (by simp)
  have hd : HasFDerivAt (fun w => Φ (w, ξ w))
      ((fderiv ℝ Φ (z, ξ z)).comp ((ContinuousLinearMap.id ℝ ℂ).prod (fderiv ℝ ξ z))) z :=
    hdiff.hasFDerivAt.comp z ((hasFDerivAt_id z).prodMk hξ.hasFDerivAt)
  simp only [JHolomorphic.dbarJ, hd.fderiv]
  rfl

theorem k2d_sobolevNorm_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ)
    (p : ℝ≥0∞) (U : Set ℂ) (f : ℂ → E) :
    DbarRegularity.sobolevNorm k p U (fun z => -f z) = DbarRegularity.sobolevNorm k p U f := by
  unfold DbarRegularity.sobolevNorm
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : iteratedFDeriv ℝ j (fun z => -f z) = fun x => -iteratedFDeriv ℝ j f x := by
    funext x
    exact iteratedFDeriv_neg_apply (𝕜 := ℝ) (i := j) (f := f) (x := x)
  rw [h]
  exact eLpNorm_neg _ _ _

theorem k2d_ofReal_prod_le {A B : Type*} [NormedAddCommGroup A] [NormedAddCommGroup B] (x : A)
    (y : B) (α : ℝ≥0∞) (hx : ENNReal.ofReal ‖x‖ ≤ α) (hy : ENNReal.ofReal ‖y‖ ≤ α) :
    ENNReal.ofReal ‖(x, y)‖ ≤ α := by
  rw [Prod.norm_def]
  rcases le_total ‖x‖ ‖y‖ with h | h
  · rw [max_eq_right h]; exact hy
  · rw [max_eq_left h]; exact hx

theorem k2d_arith (CB CJ S sξ sη β Da Db : ℝ≥0∞) (hβ1 : β ≤ 2 * S) (hβ2 : β ≤ CJ * sη)
    (hDb : Db ≤ CJ * sη) (hDa : Da ≤ CJ * sξ) :
    CB * (0 + S + β) * (β + Db) + CB * β * Da ≤ (6 * CB * CJ + CB * CJ * CJ) * (S + sξ) * sη := by
  have h1 : 0 + S + β ≤ 3 * (S + sξ) := by
    calc 0 + S + β ≤ S + 2 * S := by rw [zero_add]; gcongr
      _ ≤ 3 * (S + sξ) := by
        calc S + 2 * S = 3 * S := by ring
          _ ≤ 3 * (S + sξ) := by gcongr; exact le_self_add
  have h2 : β + Db ≤ 2 * (CJ * sη) := by
    calc β + Db ≤ CJ * sη + CJ * sη := add_le_add hβ2 hDb
      _ = 2 * (CJ * sη) := by ring
  have h3 : Da ≤ CJ * (S + sξ) := hDa.trans (by gcongr; exact le_add_self)
  calc CB * (0 + S + β) * (β + Db) + CB * β * Da
      ≤ CB * (3 * (S + sξ)) * (2 * (CJ * sη)) + CB * (CJ * sη) * (CJ * (S + sξ)) := by
        gcongr
    _ = (6 * CB * CJ + CB * CJ * CJ) * (S + sξ) * sη := by ring

theorem sobolevNorm_one_linearization_sub_le_of_dbarJ_chart_eq_zero_aux (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (J₀ : V 1 → V 1 →L[ℝ] V 1)
    (hJ₀ : IsCompatibleXiStructure H J₀) (u₀ : ℂ → V 1)
    (hu₀ : IsEmbeddedHoloDisk H J₀ e z₀ (ball 0 1) u₀) (c₀ : ℝ → ℂ)
    (hc₀ : HasDiskBoundary e z₀ (ball 0 1) u₀ c₀) (r : ℝ) (hr : 0 < r) (Φ : ℂ × V 1 → V 1)
    (hΦ : ContDiffOn ℝ ∞ Φ (closedBall (0 : ℂ) 1 ×ˢ ball (0 : V 1) r))
    (hΦ0 : ∀ z ∈ closedBall (0 : ℂ) 1, Φ (z, 0) = u₀ z ∧
      fderiv ℝ (fun v => Φ (z, v)) 0 = ContinuousLinearMap.id ℝ (V 1))
    (p : ℝ≥0∞) (hp : 2 < p) (hp' : p < ⊤) :
    ∃ (ρ₁ : ℝ) (K : ℝ≥0), 0 < ρ₁ ∧ ∀ ξ ξ' : ℂ → V 1, ContDiffOn ℝ ∞ ξ (closedBall 0 1) →
      ContDiffOn ℝ ∞ ξ' (closedBall 0 1) → ∀ s : ℝ, s ≤ ρ₁ →
      (∀ z ∈ closedBall (0 : ℂ) 1, ‖ξ z‖ ≤ s ∧ ‖ξ' z‖ ≤ s) →
      (∀ z ∈ ball (0 : ℂ) 1, ‖fderiv ℝ ξ z‖ ≤ s ∧ ‖fderiv ℝ ξ' z‖ ≤ s) →
      (∀ z ∈ ball (0 : ℂ) 1, JHolomorphic.dbarJ (Jtilde H J₀) (fun w => Φ (w, ξ w)) z = 0) →
      (∀ z ∈ ball (0 : ℂ) 1, JHolomorphic.dbarJ (Jtilde H J₀) (fun w => Φ (w, ξ' w)) z = 0) →
      DbarRegularity.sobolevNorm 1 p (ball 0 1)
          (fun z => deriv (fun τ : ℝ => JHolomorphic.dbarJ (Jtilde H J₀) (u₀ + τ • (ξ' - ξ)) z) 0) ≤
        K * (ENNReal.ofReal s + DbarRegularity.sobolevNorm 2 p (ball 0 1) ξ) *
          DbarRegularity.sobolevNorm 2 p (ball 0 1) (ξ' - ξ) := by
  set f : (V 1 → V 1 →L[ℝ] V 1) → ℂ × (V 1 × (ℂ →L[ℝ] V 1)) → V 1 := fun J x =>
    fderiv ℝ Φ (x.1, x.2.1) (1, x.2.2 1) +
      Jtilde H J (Φ (x.1, x.2.1)) (fderiv ℝ Φ (x.1, x.2.1) (Complex.I, x.2.2 Complex.I)) with hfdef
  have hu₀ne : ∀ z ∈ closedBall (0 : ℂ) 1, u₀ z ≠ 0 := fun z hz =>
    hu₀.1.2.2.1 z ⟨hz, by simp⟩
  have hΦne : ∀ z ∈ closedBall (0 : ℂ) 1, Φ (z, 0) ≠ 0 := fun z hz => by
    rw [(hΦ0 z hz).1]; exact hu₀ne z hz
  have hJt : ContDiffOn ℝ ∞ (Jtilde H J₀) {y | y ≠ 0} :=
    (jtilde_isAlmostComplexOn H hH J₀ hJ₀).1.2.1
  obtain ⟨ρ', M, hρ', hρ'r, hne, hbd⟩ :=
    exists_chart_dbar_iteratedFDeriv_le H hH J₀ hJ₀ r hr Φ hΦ hΦne f (fun _ _ => rfl)
  obtain ⟨CJ, hCJ⟩ := DbarRegularity.exists_jet_bounds_of_sobolevNorm_two (E := V 1) p hp hp'
  have hp1 : (1 : ℝ≥0∞) ≤ p := le_of_lt (lt_of_le_of_lt (by norm_num) hp)
  obtain ⟨CB, hCB⟩ := DbarRegularity.sobolevNorm_one_superposition_remainder_le
    (X := V 1 × (ℂ →L[ℝ] V 1)) (Y := V 1) p hp1 hp' ρ' M
  have hJ₀close : IsXiClose H 3 0 J₀ J₀ := fun m _ x _ => by simp
  have hb := hbd 0 (by norm_num) J₀ hJ₀ hJ₀close
  refine ⟨ρ' / 4, 6 * CB * CJ + CB * CJ * CJ, by positivity, ?_⟩
  intro ξ ξ' hξ hξ' s hs hsup hdsup hhol hhol'
  have hballsub : ∀ z ∈ ball (0 : ℂ) 1, z ∈ closedBall (0 : ℂ) 1 := fun z hz =>
    ball_subset_closedBall hz
  have hs0 : 0 ≤ s := (norm_nonneg _).trans (hsup 0 (by simp)).1
  set η : ℂ → V 1 := ξ' - ξ with hηdef
  have hη : ContDiffOn ℝ ∞ η (closedBall 0 1) := hξ'.sub hξ
  set sξ := DbarRegularity.sobolevNorm 2 p (ball 0 1) ξ with hsξ
  set sη := DbarRegularity.sobolevNorm 2 p (ball 0 1) η with hsη
  obtain ⟨-, -, hξD⟩ := hCJ ξ (hξ.of_le ENat.LEInfty.out)
  obtain ⟨hη0, hη1, hηD⟩ := hCJ η (hη.of_le ENat.LEInfty.out)
  have hdiffξ : ∀ z ∈ ball (0 : ℂ) 1, DifferentiableAt ℝ ξ z := fun z hz =>
    (hξ.differentiableOn (by simp) z (hballsub z hz)).differentiableAt
      (closedBall_mem_nhds_of_mem hz)
  have hdiffξ' : ∀ z ∈ ball (0 : ℂ) 1, DifferentiableAt ℝ ξ' z := fun z hz =>
    (hξ'.differentiableOn (by simp) z (hballsub z hz)).differentiableAt
      (closedBall_mem_nhds_of_mem hz)
  have hdiffη : ∀ z ∈ ball (0 : ℂ) 1, DifferentiableAt ℝ η z := fun z hz =>
    (hdiffξ' z hz).sub (hdiffξ z hz)
  have hfdη : ∀ z ∈ ball (0 : ℂ) 1, fderiv ℝ η z = fderiv ℝ ξ' z - fderiv ℝ ξ z := fun z hz =>
    fderiv_sub (hdiffξ' z hz) (hdiffξ z hz)
  have hsr : s < r := by linarith
  -- the jets
  set a : ℂ → V 1 × (ℂ →L[ℝ] V 1) := fun z => (ξ z, fderiv ℝ ξ z) with ha
  set b : ℂ → V 1 × (ℂ →L[ℝ] V 1) := fun z => (η z, fderiv ℝ η z) with hb'
  have hξo : ContDiffOn ℝ ∞ ξ (ball 0 1) := hξ.mono ball_subset_closedBall
  have hηo : ContDiffOn ℝ ∞ η (ball 0 1) := hη.mono ball_subset_closedBall
  have ha1 : ContDiffOn ℝ 1 a (ball 0 1) :=
    (hξo.of_le (by norm_num)).prodMk
      (hξo.fderiv_of_isOpen isOpen_ball (m := 1) (ENat.LEInfty.out (m := 2)))
  have hb1 : ContDiffOn ℝ 1 b (ball 0 1) :=
    (hηo.of_le (by norm_num)).prodMk
      (hηo.fderiv_of_isOpen isOpen_ball (m := 1) (ENat.LEInfty.out (m := 2)))
  have h2s : ENNReal.ofReal (2 * s) = 2 * ENNReal.ofReal s := by
    rw [ENNReal.ofReal_mul (by norm_num)]; simp
  have haα : ∀ z ∈ ball (0 : ℂ) 1, ENNReal.ofReal ‖a z‖ ≤ ENNReal.ofReal s := fun z hz =>
    k2d_ofReal_prod_le _ _ _ (ENNReal.ofReal_le_ofReal (hsup z (hballsub z hz)).1)
      (ENNReal.ofReal_le_ofReal (hdsup z hz).1)
  set β : ℝ≥0∞ := min (2 * ENNReal.ofReal s) (CJ * sη) with hβ
  have hbβ : ∀ z ∈ ball (0 : ℂ) 1, ENNReal.ofReal ‖b z‖ ≤ β := by
    intro z hz
    refine le_min ?_ (k2d_ofReal_prod_le _ _ _ (hη0 z (hballsub z hz)) (hη1 z hz))
    rw [← h2s]
    refine k2d_ofReal_prod_le _ _ _ (ENNReal.ofReal_le_ofReal ?_) (ENNReal.ofReal_le_ofReal ?_)
    · calc ‖η z‖ = ‖ξ' z - ξ z‖ := rfl
        _ ≤ ‖ξ' z‖ + ‖ξ z‖ := norm_sub_le _ _
        _ ≤ s + s := add_le_add (hsup z (hballsub z hz)).2 (hsup z (hballsub z hz)).1
        _ = 2 * s := by ring
    · rw [hfdη z hz]
      calc ‖fderiv ℝ ξ' z - fderiv ℝ ξ z‖ ≤ ‖fderiv ℝ ξ' z‖ + ‖fderiv ℝ ξ z‖ := norm_sub_le _ _
        _ ≤ s + s := add_le_add (hdsup z hz).2 (hdsup z hz).1
        _ = 2 * s := by ring
  have hαβ : ENNReal.ofReal s + β < ENNReal.ofReal ρ' := by
    calc ENNReal.ofReal s + β ≤ ENNReal.ofReal s + 2 * ENNReal.ofReal s := by
          gcongr; exact min_le_left _ _
      _ = ENNReal.ofReal (3 * s) := by
          rw [ENNReal.ofReal_mul (by norm_num)]; simp; ring
      _ < ENNReal.ofReal ρ' := (ENNReal.ofReal_lt_ofReal_iff hρ').2 (by linarith)
  have hR := hCB (f J₀) (f J₀) (M * 0) hb.1 (hb.1.of_le (by norm_num))
    (fun x hx => (hb.2 x hx).1) (fun x hx => (hb.2 x hx).2) a b (ENNReal.ofReal s) β ha1 hb1
    haα hbβ hαβ
  -- the remainder is `-L η` on the open disk
  have hJ₀diff : ∀ z ∈ ball (0 : ℂ) 1, DifferentiableAt ℝ (Jtilde H J₀) (u₀ z) := fun z hz =>
    (hJt.contDiffAt (isOpen_ne.mem_nhds (hu₀ne z (hballsub z hz)))).differentiableAt (by simp)
  have hEq : Set.EqOn
      (fun z => deriv (fun τ : ℝ => JHolomorphic.dbarJ (Jtilde H J₀) (u₀ + τ • (ξ' - ξ)) z) 0)
      (fun z => -(f J₀ (z, a z + b z) - f J₀ (z, a z) -
        fderiv ℝ (fun x => f J₀ (z, x)) 0 (b z))) (ball 0 1) := by
    intro z hz
    have hξr : ξ z ∈ ball (0 : V 1) r :=
      mem_ball_zero_iff.2 (((hsup z (hballsub z hz)).1).trans_lt hsr)
    have hξ'r : ξ' z ∈ ball (0 : V 1) r :=
      mem_ball_zero_iff.2 (((hsup z (hballsub z hz)).2).trans_lt hsr)
    have h1 := hhol z hz
    have h2 := hhol' z hz
    rw [k2d_chain r Φ hΦ _ ξ z hz (hdiffξ z hz) hξr] at h1
    rw [k2d_chain r Φ hΦ _ ξ' z hz (hdiffξ' z hz) hξ'r] at h2
    have hfa : f J₀ (z, a z) = 0 := h1
    have hab : a z + b z = (ξ' z, fderiv ℝ ξ' z) := by
      show (ξ z, fderiv ℝ ξ z) + (η z, fderiv ℝ η z) = _
      rw [Prod.mk_add_mk, hfdη z hz]
      congr 1
      · show ξ z + (ξ' z - ξ z) = ξ' z
        abel
      · abel
    have hfab : f J₀ (z, a z + b z) = 0 := by rw [hab]; exact h2
    have hlin := JHolomorphic.deriv_dbarJ_eq_fderiv_chart (Jtilde H J₀) u₀ r hr Φ hΦ hΦ0 (f J₀)
      (fun _ => rfl) z hz (hJ₀diff z hz) η (hdiffη z hz)
    show deriv _ 0 = -(f J₀ (z, a z + b z) - f J₀ (z, a z) -
      fderiv ℝ (fun x => f J₀ (z, x)) 0 (b z))
    rw [hfab, hfa, hlin]
    simp only [sub_self, zero_sub, neg_neg, neg_zero]
    rfl
  rw [DbarRegularity.sobolevNorm_congr_of_eqOn 1 p _ isOpen_ball _ _ hEq,
    k2d_sobolevNorm_neg]
  have hDa : eLpNorm (fun z => fderiv ℝ a z) p (volume.restrict (ball 0 1)) ≤ CJ * sξ := hξD
  have hDb : eLpNorm (fun z => fderiv ℝ b z) p (volume.restrict (ball 0 1)) ≤ CJ * sη := hηD
  have hM0 : ENNReal.ofReal (M * 0) = 0 := by simp
  rw [hM0] at hR
  refine hR.trans ?_
  push_cast
  exact k2d_arith _ _ _ _ _ _ _ _ (min_le_left _ _) (min_le_right _ _) hDb hDa

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem solution (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (J₀ : V 1 → V 1 →L[ℝ] V 1)
    (hJ₀ : IsCompatibleXiStructure H J₀) (u₀ : ℂ → V 1)
    (hu₀ : IsEmbeddedHoloDisk H J₀ e z₀ (ball 0 1) u₀) (c₀ : ℝ → ℂ)
    (hc₀ : HasDiskBoundary e z₀ (ball 0 1) u₀ c₀) (r : ℝ) (hr : 0 < r) (Φ : ℂ × V 1 → V 1)
    (hΦ : ContDiffOn ℝ ∞ Φ (closedBall (0 : ℂ) 1 ×ˢ ball (0 : V 1) r))
    (hΦ0 : ∀ z ∈ closedBall (0 : ℂ) 1, Φ (z, 0) = u₀ z ∧
      fderiv ℝ (fun v => Φ (z, v)) 0 = ContinuousLinearMap.id ℝ (V 1))
    (p : ℝ≥0∞) (hp : 2 < p) (hp' : p < ⊤) :
    ∃ (ρ₁ : ℝ) (K : ℝ≥0), 0 < ρ₁ ∧ ∀ ξ ξ' : ℂ → V 1, ContDiffOn ℝ ∞ ξ (closedBall 0 1) →
      ContDiffOn ℝ ∞ ξ' (closedBall 0 1) → ∀ s : ℝ, s ≤ ρ₁ →
      (∀ z ∈ closedBall (0 : ℂ) 1, ‖ξ z‖ ≤ s ∧ ‖ξ' z‖ ≤ s) →
      (∀ z ∈ ball (0 : ℂ) 1, ‖fderiv ℝ ξ z‖ ≤ s ∧ ‖fderiv ℝ ξ' z‖ ≤ s) →
      (∀ z ∈ ball (0 : ℂ) 1, JHolomorphic.dbarJ (Jtilde H J₀) (fun w => Φ (w, ξ w)) z = 0) →
      (∀ z ∈ ball (0 : ℂ) 1, JHolomorphic.dbarJ (Jtilde H J₀) (fun w => Φ (w, ξ' w)) z = 0) →
      DbarRegularity.sobolevNorm 1 p (ball 0 1)
          (fun z => deriv (fun τ : ℝ => JHolomorphic.dbarJ (Jtilde H J₀) (u₀ + τ • (ξ' - ξ)) z) 0) ≤
        K * (ENNReal.ofReal s + DbarRegularity.sobolevNorm 2 p (ball 0 1) ξ) *
          DbarRegularity.sobolevNorm 2 p (ball 0 1) (ξ' - ξ) :=
  sobolevNorm_one_linearization_sub_le_of_dbarJ_chart_eq_zero_aux H hH e ρ he z₀ hz₀ J₀ hJ₀ u₀ hu₀ c₀ hc₀ r hr Φ hΦ hΦ0 p hp hp'
