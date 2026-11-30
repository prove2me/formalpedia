-- Prove2me | solution 1 for DirKKTBilevel.VP.Supplement.lemma_3_1
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:12:33.866605+00:00
-- url     : https://prove2.me/submissions/03f9c4d7-4151-4650-916a-70e0d680c377

import Mathlib
import Definitions.hex_b3.hex_0e.Def_DirKKTBilevel_VP_Model
import Definitions.hex_93.hex_83.Def_DirKKTBilevel_VP_Supplement_Variational
import Definitions.hex_5a.hex_17.Def_DirKKTBilevel_VP_Supplement_Sensitivity

open Filter Topology
open NonconvexSplitting.Shared SetConstrSOC.Directional DirKKTBilevel.VP

open DirKKTBilevel
open DirKKTBilevel.VP
open DirKKTBilevel.VP.Supplement

/-- Lemma 3.1, p. 8: let `z̄` solve (P) `min obj(z)` s.t. `con(z) ≤ 0` (a local minimizer, the
sense in which the lemma is applied in the proof of Theorem 5.2), let `obj` be directionally
Lipschitz continuous at `z̄` in direction `u`, and let `con(z) ≤ 0` satisfy the directional MSCQ at
`z̄` in direction `u` (which includes feasibility of `z̄`). Then (P) is calm at `z̄` in direction
`u`. -/
theorem solution {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] {q : ℕ} (obj : X → ℝ) (con : X → E q) (z u : X)
    (hsol : IsLocalMinOn obj {w | ∀ j, con w j ≤ 0} z)
    (hLip : DirLipschitzAt obj z u) (hMSCQ : DirMSCQ con z u) :
    IsCalmDir obj con z u := by
      obtain ⟨L, ε₁, δ₁, hL, hε₁, hδ₁, hLip⟩ := hLip
      obtain ⟨hfeas, κ, ε₂, δ₂, hκ, hε₂, hδ₂, hMS⟩ := hMSCQ
      have hmin : ∀ᶠ x in 𝓝[{w | ∀ j, con w j ≤ 0}] z, obj z ≤ obj x := hsol
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.1 hmin
      have hloc : ∀ w, ‖w - z‖ < r → (∀ j, con w j ≤ 0) → obj z ≤ obj w := by
        intro w hw hf
        exact hball ⟨by simpa [Metric.mem_ball, dist_eq_norm] using hw, hf⟩
      obtain ⟨η, hη, hη2, hη8⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 2 ∧ η ≤ δ₁ / 8 :=
        ⟨min (1 / 2) (δ₁ / 8), lt_min (by norm_num) (by positivity), min_le_left _ _,
          min_le_right _ _⟩
      refine ⟨min (ε₁ / 2) (min ε₂ (r / 2)), min (δ₁ / 4) δ₂, 2 * L * κ / η,
        by positivity, by positivity, by positivity, ?_⟩
      intro α _ w hw hcon
      obtain ⟨hwε, hwδ⟩ := hw
      have hwε₁ : ‖w - z‖ < ε₁ / 2 := lt_of_lt_of_le hwε (min_le_left _ _)
      have hwε₂ : ‖w - z‖ < ε₂ :=
        lt_of_lt_of_le hwε ((min_le_right _ _).trans (min_le_left _ _))
      have hwr : ‖w - z‖ < r / 2 :=
        lt_of_lt_of_le hwε ((min_le_right _ _).trans (min_le_right _ _))
      have hwδ₁ : ‖‖u‖ • (w - z) - ‖w - z‖ • u‖ ≤ δ₁ / 4 * ‖w - z‖ * ‖u‖ :=
        hwδ.trans (by gcongr; exact min_le_left _ _)
      have hwδ₂ : ‖‖u‖ • (w - z) - ‖w - z‖ • u‖ ≤ δ₂ * ‖w - z‖ * ‖u‖ :=
        hwδ.trans (by gcongr; exact min_le_right _ _)
      have hw1 : w - z ∈ dirNbhd ε₁ δ₁ u := by
        refine ⟨by linarith, hwδ₁.trans ?_⟩
        gcongr
        linarith
      have hαn := norm_nonneg α
      by_cases hcase : η * ‖w - z‖ ≤ 2 * κ * ‖α‖
      · have h0 : z - z ∈ dirNbhd ε₁ δ₁ u := by
          refine ⟨by simpa using hε₁, by simp⟩
        have h1 := hLip w z hw1 h0
        rw [Real.norm_eq_abs] at h1
        have h2 := neg_le_of_abs_le h1
        have h3 : L * ‖w - z‖ ≤ 2 * L * κ / η * ‖α‖ := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hη]
          nlinarith
        linarith
      · push Not at hcase
        have hpos : ‖posPart (con w)‖ ≤ ‖α‖ := by
          rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
          apply Real.sqrt_le_sqrt
          apply Finset.sum_le_sum
          intro j _
          have hj := hcon j
          have h1 : ‖posPart (con w) j‖ ≤ ‖α j‖ := by
            have : posPart (con w) j = max (con w j) 0 := rfl
            rw [this, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
            exact max_le (by linarith [neg_abs_le (α j)]) (abs_nonneg _)
          gcongr
        obtain ⟨w₀, hw₀F, hw₀⟩ : ∃ w₀, (∀ j, con w₀ j ≤ 0) ∧ ‖w - w₀‖ ≤ 2 * κ * ‖α‖ := by
          rcases hαn.eq_or_lt with hα0 | hα0
          · have hα : α = 0 := norm_eq_zero.1 hα0.symm
            subst hα
            exact ⟨w, fun j => by simpa using hcon j, by simp⟩
          · have hlt : Metric.infEDist w {w | ∀ j, con w j ≤ 0} < ENNReal.ofReal (2 * κ * ‖α‖) := by
              refine lt_of_le_of_lt (hMS w ⟨hwε₂, hwδ₂⟩) ?_
              rw [ENNReal.ofReal_lt_ofReal_iff (by positivity)]
              have : κ * ‖posPart (con w)‖ ≤ κ * ‖α‖ := by gcongr
              have : 0 < κ * ‖α‖ := by positivity
              linarith
            obtain ⟨w₀, hw₀F, hw₀⟩ := Metric.infEDist_lt_iff.1 hlt
            refine ⟨w₀, hw₀F, ?_⟩
            rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff (by positivity), dist_eq_norm] at hw₀
            exact hw₀.le
        have hd : ‖w - w₀‖ ≤ η * ‖w - z‖ := hw₀.trans hcase.le
        have hwn := norm_nonneg (w - z)
        have hun := norm_nonneg u
        have hd2 : η * ‖w - z‖ ≤ 1 / 2 * ‖w - z‖ := by gcongr
        have habs : |‖w - z‖ - ‖w₀ - z‖| ≤ ‖w - w₀‖ := by
          have := abs_norm_sub_norm_le (w - z) (w₀ - z)
          simpa using this
        have habs' := abs_le.1 habs
        have hup : ‖w₀ - z‖ ≤ 2 * ‖w - z‖ := by linarith [habs'.1]
        have hlow : ‖w - z‖ ≤ 2 * ‖w₀ - z‖ := by linarith [habs'.2]
        have hw01 : w₀ - z ∈ dirNbhd ε₁ δ₁ u := by
          refine ⟨by linarith, ?_⟩
          have heq : ‖u‖ • (w₀ - z) - ‖w₀ - z‖ • u =
              (‖u‖ • (w - z) - ‖w - z‖ • u) - ‖u‖ • (w - w₀) + (‖w - z‖ - ‖w₀ - z‖) • u := by
            simp only [smul_sub, sub_smul]
            abel
          rw [heq]
          calc _ ≤ ‖‖u‖ • (w - z) - ‖w - z‖ • u‖ + ‖‖u‖ • (w - w₀)‖
                  + ‖(‖w - z‖ - ‖w₀ - z‖) • u‖ :=
                (norm_add_le _ _).trans (by gcongr; exact norm_sub_le _ _)
            _ ≤ δ₁ / 4 * ‖w - z‖ * ‖u‖ + ‖u‖ * ‖w - w₀‖ + ‖w - w₀‖ * ‖u‖ := by
                rw [norm_smul, norm_smul, norm_norm, Real.norm_eq_abs]
                gcongr
            _ ≤ δ₁ / 4 * ‖w - z‖ * ‖u‖ + ‖u‖ * (δ₁ / 8 * ‖w - z‖) + (δ₁ / 8 * ‖w - z‖) * ‖u‖ := by
                have : ‖w - w₀‖ ≤ δ₁ / 8 * ‖w - z‖ := hd.trans (by gcongr)
                gcongr
            _ = δ₁ / 2 * ‖w - z‖ * ‖u‖ := by ring
            _ ≤ δ₁ / 2 * (2 * ‖w₀ - z‖) * ‖u‖ := by gcongr
            _ = δ₁ * ‖w₀ - z‖ * ‖u‖ := by ring
        have hm : obj z ≤ obj w₀ := hloc w₀ (by linarith) hw₀F
        have h1 := hLip w w₀ hw1 hw01
        rw [Real.norm_eq_abs] at h1
        have h2 := neg_le_of_abs_le h1
        have h3 : L * ‖w - w₀‖ ≤ L * (2 * κ * ‖α‖) := by gcongr
        have h4 : L * (2 * κ * ‖α‖) ≤ 2 * L * κ / η * ‖α‖ := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hη]
          have : 0 ≤ 2 * L * κ * ‖α‖ := by positivity
          nlinarith
        linarith
