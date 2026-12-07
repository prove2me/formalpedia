-- Prove2me | solution 1 for MPBSelect.Supplement.theorem_EC_1
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T02:17:02.238559+00:00
-- url     : https://prove2.me/submissions/28989dad-318a-4991-bbd1-01e41bf24eab

import Mathlib
import Definitions.hex_5f.hex_da.Def_MPBSelect_Supplement_Nonunique

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

open MPBSelect
open MPBSelect.Supplement

/-- **Theorem EC.1 (extension to non-unique MPBs).**
Kim, Kim, Song, *Selection of the Most Probable Best*, arXiv:2207.07533v2,
Theorem EC.1, p.ec14 (PDF p.57), equation (EC.29).

For the set-valued MPB estimator, the false-selection LDR is at least the minimum over
`⋃_{ell∈i*} Ξ_ell` of `(min_{ell∈i*} W_i^ell(θ_b)) G_i(θ_b)`. -/
theorem solution {k B : ℕ} (P : NonuniqueProblem k B)
    (α : Fin k → Fin B → ℝ)
    (hαsum : ∑ i, ∑ b, α i b = 1) (hαnonneg : ∀ i b, 0 ≤ α i b)
    (N : ℕ → Fin k → Fin B → ℕ)
    (hNtotal : ∀ n, ∑ i, ∑ b, N n i b = n)
    (hNratio : ∀ i b, Tendsto (fun n : ℕ => (N n i b : ℝ) / (n : ℝ)) atTop (𝓝 (α i b)))
    (hNinf : ∀ i b, Tendsto (fun n => N n i b) atTop atTop)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y : Fin k → Fin B → ℕ → Ω → ℝ) (hY : P.IsGaussianSamples μ Y)
    (pr : GaussianPrior k B) :
    P.ldrLowerBound α ≤ eventLiminfRate μ (fun n => P.falseSelectionEvent pr N Y n) := by
      have lemA : ∀ M : Fin B → Fin k, ∃ T : Finset (Fin B),
          MPBSelect.Supplement.mpbSet P.p M ≠ P.mpbSet →
          (∀ b ∈ T, M b ≠ P.ib b) ∧ P.ldrLowerBound α ≤ ((∑ b ∈ T, P.G α (M b) b : ℝ) : EReal) := by
        have raw : ∀ (M : Fin B → Fin k), MPBSelect.Supplement.mpbSet P.p M ≠ P.mpbSet →
            ∃ T : Finset (Fin B), (∀ b ∈ T, M b ≠ P.ib b) ∧
              P.ldrLowerBound α ≤ ((∑ b ∈ T, P.G α (M b) b : ℝ) : EReal) := by
          intro M hM
          classical
          -- Step 1
          have step1 : ∃ ell ∈ P.mpbSet, ∃ j, j ≠ ell ∧
              MPBSelect.prefProb P.p M ell - MPBSelect.prefProb P.p M j ≤ 0 ∧
              (0 < P.dEll ell j ∨ MPBSelect.prefProb P.p M ell - MPBSelect.prefProb P.p M j < 0) := by
            by_cases h : ∃ ell ∈ P.mpbSet, ell ∉ MPBSelect.Supplement.mpbSet P.p M
            · obtain ⟨ell, hell, hn⟩ := h
              simp only [MPBSelect.Supplement.mpbSet, Finset.mem_filter, Finset.mem_univ, true_and,
                not_forall, not_le] at hn
              obtain ⟨j, hj⟩ := hn
              refine ⟨ell, hell, j, ?_, by linarith, Or.inr (by linarith)⟩
              rintro rfl; exact lt_irrefl _ hj
            · push Not at h
              have hsub : P.mpbSet ⊆ MPBSelect.Supplement.mpbSet P.p M := fun x hx => h x hx
              have : ∃ j ∈ MPBSelect.Supplement.mpbSet P.p M, j ∉ P.mpbSet := by
                by_contra hc
                push Not at hc
                exact hM (Finset.Subset.antisymm hc hsub)
              obtain ⟨j, hj, hjn⟩ := this
              obtain ⟨ell, hell⟩ := P.mpbSet_nonempty
              have hellM := hsub hell
              simp only [MPBSelect.Supplement.mpbSet, Finset.mem_filter, Finset.mem_univ, true_and] at hj hellM
              have hell' := hell
              simp only [NonuniqueProblem.mpbSet, Finset.mem_filter, Finset.mem_univ, true_and,
                not_forall, not_le] at hjn hell'
              obtain ⟨i, hi⟩ := hjn
              refine ⟨ell, hell, j, ?_, by linarith [hj ell, hellM j], Or.inl ?_⟩
              · rintro rfl; exact absurd hell (by
                  simp only [NonuniqueProblem.mpbSet, Finset.mem_filter, Finset.mem_univ, true_and,
                    not_forall, not_le]; exact ⟨i, hi⟩)
              · unfold NonuniqueProblem.dEll; linarith [hell' i]
          obtain ⟨ell, hell, j, hjell, hQ, hcase⟩ := step1
          have hell' := hell
          simp only [NonuniqueProblem.mpbSet, Finset.mem_filter, Finset.mem_univ, true_and] at hell'
          have hd0 : 0 ≤ P.dEll ell j := by unfold NonuniqueProblem.dEll; linarith [hell' j]
          have hminD : ∀ j', j' ≠ ell → P.minDEll ell ≤ P.dEll ell j' := by
            intro j' hj'
            apply csInf_le
            · refine ((Set.finite_range (fun j'' => P.dEll ell j'')).subset ?_).bddBelow
              rintro z ⟨j'', -, rfl⟩; exact ⟨j'', rfl⟩
            · exact ⟨j', hj', rfl⟩
          set T : Finset (Fin B) := Finset.univ.filter (fun b => M b ≠ P.ib b ∧ M b ≠ ell) with hT
          have hmemT : ∀ b, b ∈ T ↔ M b ≠ P.ib b ∧ M b ≠ ell := by
            intro b; simp [hT]
          let c : Fin B → ℝ := fun b => if P.ib b = ell then min (P.minDEll ell) (P.dEll ell (M b) / 2)
            else P.dEll ell (M b)
          let w : Fin B → ℝ := fun b => max (c b / P.p b) 1
          have hw1 : ∀ b, 1 ≤ w b := fun b => le_max_right _ _
          have hwpos : ∀ b, 0 < w b := fun b => lt_of_lt_of_le one_pos (hw1 b)
          have hwEll : ∀ b ∈ T, P.wEll ell (M b) b = ((w b : ℝ) : EReal) := by
            intro b hb
            have hx : (M b, b) ∈ P.xiEll ell := by
              simp only [NonuniqueProblem.xiEll, Finset.mem_filter, Finset.mem_univ, true_and]
              exact (hmemT b).1 hb
            unfold NonuniqueProblem.wEll
            rw [if_pos hx]
            by_cases h : P.ib b = ell <;> simp [w, c, h]
          let r : Fin B → ℝ := fun b => (if P.ib b = ell then P.p b else 0) + (if M b = j then P.p b else 0)
          have hr0 : ∀ b, 0 ≤ r b := by
            intro b; have := P.p_pos b
            simp only [r]; split_ifs <;> linarith
          -- gap inequality
          have hgap : P.dEll ell j - (MPBSelect.prefProb P.p M ell - MPBSelect.prefProb P.p M j)
              ≤ ∑ b ∈ T, r b := by
            rw [hT, Finset.sum_filter]
            have : P.dEll ell j - (MPBSelect.prefProb P.p M ell - MPBSelect.prefProb P.p M j) =
                ∑ b, ((if P.ib b = ell then P.p b else 0) - (if P.ib b = j then P.p b else 0)
                  - (if M b = ell then P.p b else 0) + (if M b = j then P.p b else 0)) := by
              simp only [NonuniqueProblem.dEll, MPBSelect.prefProb, Finset.sum_add_distrib,
                Finset.sum_sub_distrib]
              ring
            rw [this]
            apply Finset.sum_le_sum
            intro b _
            have hp := P.p_pos b
            simp only [r]
            by_cases h1 : M b = P.ib b
            · rw [if_neg (fun h => h.1 h1 : ¬(M b ≠ P.ib b ∧ M b ≠ ell))]
              rw [h1]; split_ifs <;> linarith
            · by_cases h2 : M b = ell
              · rw [if_neg (fun h => h.2 h2 : ¬(M b ≠ P.ib b ∧ M b ≠ ell))]
                have h3 : P.ib b ≠ ell := fun h => h1 (h2.trans h.symm)
                have h4 : M b ≠ j := fun h => hjell (h.symm.trans h2)
                rw [if_neg h3, if_pos h2, if_neg h4]
                split_ifs <;> linarith
              · rw [if_pos (show M b ≠ P.ib b ∧ M b ≠ ell from ⟨h1, h2⟩), if_neg h2]
                have : 0 ≤ (if P.ib b = j then P.p b else 0) := by split_ifs <;> linarith
                linarith
          have hR : P.dEll ell j ≤ ∑ b ∈ T, r b := by linarith
          -- Step 3
          have hsum1 : 1 ≤ ∑ b ∈ T, 1 / w b := by
            have hnn : ∀ b ∈ T, 0 ≤ 1 / w b := fun b _ => (one_div_pos.2 (hwpos b)).le
            rcases lt_or_eq_of_le hd0 with hdpos | hdz
            · have hper : ∀ b ∈ T, min 1 (r b / P.dEll ell j) ≤ 1 / w b := by
                intro b hb
                have hp := P.p_pos b
                obtain ⟨hb1, hb2⟩ := (hmemT b).1 hb
                by_cases hcp : c b / P.p b ≤ 1
                · have : w b = 1 := max_eq_right hcp
                  rw [this, div_one]; exact min_le_left _ _
                · push Not at hcp
                  have hwb : w b = c b / P.p b := max_eq_left hcp.le
                  have hcpos : 0 < c b := by
                    have := (one_lt_div hp).1 hcp; linarith
                  apply (min_le_right _ _).trans
                  rw [hwb, one_div_div, div_le_div_iff₀ hdpos hcpos]
                  simp only [r, c] at hcpos ⊢
                  by_cases hi : P.ib b = ell
                  · simp only [hi, if_true] at hcpos ⊢
                    by_cases hmj : M b = j
                    · rw [if_pos hmj]
                      have := min_le_right (P.minDEll ell) (P.dEll ell (M b) / 2)
                      rw [hmj] at this ⊢
                      nlinarith
                    · rw [if_neg hmj]
                      have := min_le_left (P.minDEll ell) (P.dEll ell (M b) / 2)
                      have := hminD j hjell
                      nlinarith
                  · simp only [hi, if_false] at hcpos ⊢
                    by_cases hmj : M b = j
                    · rw [if_pos hmj, hmj]; nlinarith
                    · rw [if_neg hmj]; nlinarith
              by_cases hex : ∃ b ∈ T, 1 ≤ r b / P.dEll ell j
              · obtain ⟨b, hb, hb1⟩ := hex
                calc (1:ℝ) = min 1 (r b / P.dEll ell j) := (min_eq_left hb1).symm
                  _ ≤ 1 / w b := hper b hb
                  _ ≤ ∑ b ∈ T, 1 / w b := Finset.single_le_sum hnn hb
              · push Not at hex
                calc (1:ℝ) ≤ (∑ b ∈ T, r b) / P.dEll ell j := by rw [le_div_iff₀ hdpos]; linarith
                  _ = ∑ b ∈ T, min 1 (r b / P.dEll ell j) := by
                    rw [Finset.sum_div]
                    exact Finset.sum_congr rfl (fun b hb => (min_eq_right (hex b hb).le).symm)
                  _ ≤ ∑ b ∈ T, 1 / w b := Finset.sum_le_sum hper
            · have hlt : MPBSelect.prefProb P.p M ell - MPBSelect.prefProb P.p M j < 0 := by
                rcases hcase with h | h
                · linarith
                · exact h
              have hRpos : 0 < ∑ b ∈ T, r b := by linarith
              obtain ⟨b, hb, hrb⟩ : ∃ b ∈ T, 0 < r b := by
                by_contra hc; push Not at hc
                linarith [Finset.sum_nonpos hc]
              have hp := P.p_pos b
              have hcb : c b ≤ 0 := by
                simp only [c]
                by_cases hi : P.ib b = ell
                · rw [if_pos hi]
                  linarith [min_le_left (P.minDEll ell) (P.dEll ell (M b) / 2), hminD j hjell]
                · rw [if_neg hi]
                  have hmj : M b = j := by
                    by_contra hmj; simp [r, hi, hmj] at hrb
                  rw [hmj]; linarith
              have : w b = 1 := max_eq_right (by
                have : c b / P.p b ≤ 0 := div_nonpos_of_nonpos_of_nonneg hcb hp.le
                linarith)
              calc (1:ℝ) = 1 / w b := by rw [this]; norm_num
                _ ≤ ∑ b ∈ T, 1 / w b := Finset.single_le_sum hnn hb
          have hTne : T.Nonempty := by
            by_contra h
            rw [Finset.not_nonempty_iff_eq_empty] at h
            rw [h, Finset.sum_empty] at hsum1; linarith
          have hG : ∀ i b, 0 ≤ P.G α i b := by
            intro i b
            unfold NonuniqueProblem.G
            split_ifs with h
            · apply div_nonneg (sq_nonneg _)
              apply mul_nonneg zero_le_two
              exact add_nonneg (div_nonneg (sq_nonneg _) h.1.le) (div_nonneg (sq_nonneg _) h.2.le)
            · exact le_rfl
          obtain ⟨b0, hb0, hmin⟩ := Finset.exists_min_image T (fun b => w b * P.G α (M b) b) hTne
          have hkey : w b0 * P.G α (M b0) b0 ≤ ∑ b ∈ T, P.G α (M b) b := by
            calc w b0 * P.G α (M b0) b0 ≤ (w b0 * P.G α (M b0) b0) * ∑ b ∈ T, 1 / w b :=
                  le_mul_of_one_le_right (mul_nonneg (hwpos b0).le (hG _ _)) hsum1
              _ = ∑ b ∈ T, (w b0 * P.G α (M b0) b0) * (1 / w b) := by rw [Finset.mul_sum]
              _ ≤ ∑ b ∈ T, (w b * P.G α (M b) b) * (1 / w b) := by
                  apply Finset.sum_le_sum; intro b hb
                  exact mul_le_mul_of_nonneg_right (hmin b hb) (one_div_pos.2 (hwpos b)).le
              _ = ∑ b ∈ T, P.G α (M b) b := by
                  apply Finset.sum_congr rfl; intro b _
                  field_simp [(hwpos b).ne']
          refine ⟨T, fun b hb => ((hmemT b).1 hb).1, ?_⟩
          have hact : (M b0, b0) ∈ P.activePairs := by
            simp only [NonuniqueProblem.activePairs, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨ell, hell, ?_⟩
            simp only [NonuniqueProblem.xiEll, Finset.mem_filter, Finset.mem_univ, true_and]
            exact (hmemT b0).1 hb0
          calc P.ldrLowerBound α ≤ P.minWeight (M b0) b0 * (P.G α (M b0) b0 : EReal) :=
                sInf_le ⟨(M b0, b0), hact, rfl⟩
            _ ≤ P.wEll ell (M b0) b0 * (P.G α (M b0) b0 : EReal) := by
                apply mul_le_mul_of_nonneg_right
                · exact sInf_le ⟨ell, hell, rfl⟩
                · exact_mod_cast hG _ _
            _ = ((w b0 * P.G α (M b0) b0 : ℝ) : EReal) := by
                rw [hwEll b0 hb0, EReal.coe_mul]
            _ ≤ _ := by exact_mod_cast hkey
        intro M
        by_cases hb : MPBSelect.Supplement.mpbSet P.p M ≠ P.mpbSet
        · obtain ⟨T, h1, h2⟩ := raw M hb
          exact ⟨T, fun _ => ⟨h1, h2⟩⟩
        · exact ⟨∅, fun h => absurd h hb⟩
      obtain ⟨D, hDdef⟩ : ∃ f : ℕ → Fin k → Fin B → ℝ,
          f = fun n j b => pr.prec j b + (N n j b : ℝ) / P.lam j b ^ 2 := ⟨_, rfl⟩
      obtain ⟨Em, hEmdef⟩ : ∃ f : ℕ → Fin k → Fin B → ℝ,
          f = fun n j b => pr.prec j b * pr.mean j b / D n j b +
            (1 / P.lam j b ^ 2) / D n j b * (N n j b : ℝ) * P.y j b := ⟨_, rfl⟩
      obtain ⟨V, hVdef⟩ : ∃ f : ℕ → Fin k → Fin B → ℝ,
          f = fun n j b => ((1 / P.lam j b ^ 2) / D n j b) ^ 2 * (N n j b : ℝ) * P.lam j b ^ 2 :=
        ⟨_, rfl⟩
      have lemB1 : ∀ (n : ℕ) (M : Fin B → Fin k) (T : Finset (Fin B)), (∀ b ∈ T, M b ≠ P.ib b) →
          ∀ (s : Fin B → ℝ), (∀ b, 0 ≤ s b) →
          μ {ω | ∀ b ∈ T, staticMean P.lam pr N Y n (M b) b ω ≤ staticMean P.lam pr N Y n (P.ib b) b ω}
            ≤ ENNReal.ofReal (Real.exp (∑ b ∈ T, (s b * (Em n (P.ib b) b - Em n (M b) b) +
                s b ^ 2 * (V n (P.ib b) b + V n (M b) b) / 2))) := by
        intro n M T hT s hs
        have raw :
            let w : Fin k → Fin B → ℝ := fun j b => (1 / P.lam j b ^ 2) / (pr.prec j b + (N n j b : ℝ) / P.lam j b ^ 2)
            let A : Fin k → Fin B → ℝ := fun j b => pr.prec j b * pr.mean j b / (pr.prec j b + (N n j b : ℝ) / P.lam j b ^ 2)
            let Em : Fin k → Fin B → ℝ := fun j b => A j b + w j b * (N n j b : ℝ) * P.y j b
            let V : Fin k → Fin B → ℝ := fun j b => w j b ^ 2 * (N n j b : ℝ) * P.lam j b ^ 2
            μ {ω | ∀ b ∈ T, staticMean P.lam pr N Y n (M b) b ω ≤ staticMean P.lam pr N Y n (P.ib b) b ω}
              ≤ ENNReal.ofReal (Real.exp (∑ b ∈ T, (s b * (Em (P.ib b) b - Em (M b) b) + s b ^ 2 * (V (P.ib b) b + V (M b) b) / 2)))  := by
          intro w A Em V
          classical
          obtain ⟨hYm, hInd⟩ := hY
          let c : Fin k × Fin B → ℝ := fun cell => if cell.2 ∈ T then
            (if cell.1 = P.ib cell.2 then s cell.2 * w cell.1 cell.2
              else if cell.1 = M cell.2 then -(s cell.2 * w cell.1 cell.2) else 0) else 0
          have key : ∀ F : ℝ → Fin k × Fin B → ℝ, (∀ cell, F 0 cell = 0) →
              ∑ cell, F (c cell) cell = ∑ b ∈ T, (F (s b * w (P.ib b) b) (P.ib b, b)
                + F (-(s b * w (M b) b)) (M b, b)) := by
            intro F hF
            rw [Fintype.sum_prod_type, Finset.sum_comm]
            rw [← Finset.sum_subset (Finset.subset_univ T)]
            · apply Finset.sum_congr rfl
              intro b hb
              rw [Fintype.sum_eq_add (P.ib b) (M b) (hT b hb).symm]
              · simp [c, hb, hT b hb]
              · intro j hj; simp [c, hb, hj.1, hj.2, hF]
            · intro b _ hb
              simp [c, hb, hF]
          let K : ℕ := ∑ cell : Fin k × Fin B, N n cell.1 cell.2 + 1
          let Q : Finset ((Fin k × Fin B) × ℕ) :=
            (Finset.univ ×ˢ Finset.range K).filter (fun q => q.2 < N n q.1.1 q.1.2)
          have hQ : ∀ q : (Fin k × Fin B) × ℕ, q ∈ Q ↔ q.1 ∈ Finset.univ ∧ q.2 ∈ Finset.range (N n q.1.1 q.1.2) := by
            intro q
            simp only [Q, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, Finset.mem_range, true_and]
            constructor
            · exact fun h => h.2
            · intro h
              refine ⟨?_, h⟩
              have : N n q.1.1 q.1.2 ≤ ∑ cell : Fin k × Fin B, N n cell.1 cell.2 :=
                Finset.single_le_sum (f := fun cell : Fin k × Fin B => N n cell.1 cell.2)
                  (fun _ _ => Nat.zero_le _) (Finset.mem_univ q.1)
              omega
          let X : (Fin k × Fin B) × ℕ → Ω → ℝ := fun q ω => c q.1 * Y q.1.1 q.1.2 q.2 ω
          let S : Fin k × Fin B → Ω → ℝ := fun cell ω => ∑ r ∈ Finset.range (N n cell.1 cell.2), Y cell.1 cell.2 r ω
          let Cst : ℝ := ∑ b ∈ T, s b * (A (P.ib b) b - A (M b) b)
          let L : Ω → ℝ := fun ω => Cst + ∑ q ∈ Q, X q ω
          have hmean : ∀ j b ω, staticMean P.lam pr N Y n j b ω = A j b + w j b * S (j, b) ω := by
            intro j b ω
            simp only [staticMean, A, w, S]
            ring
          have hL : ∀ ω, L ω = ∑ b ∈ T, s b * (staticMean P.lam pr N Y n (P.ib b) b ω
              - staticMean P.lam pr N Y n (M b) b ω) := by
            intro ω
            have h1 : ∑ q ∈ Q, X q ω = ∑ cell, c cell * S cell ω := by
              rw [Finset.sum_finset_product Q Finset.univ (fun cell => Finset.range (N n cell.1 cell.2)) hQ]
              apply Finset.sum_congr rfl
              intro cell _
              simp only [X, S, Finset.mul_sum]
            simp only [L]
            rw [h1, key (fun x cell => x * S cell ω) (fun _ => zero_mul _)]
            simp only [Cst]
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro b _
            rw [hmean, hmean]
            ring
          have hsub : {ω | ∀ b ∈ T, staticMean P.lam pr N Y n (M b) b ω ≤ staticMean P.lam pr N Y n (P.ib b) b ω}
              ⊆ {ω | 0 ≤ L ω} := by
            intro ω hω
            simp only [Set.mem_ofPred_eq] at hω ⊢
            rw [hL]
            exact Finset.sum_nonneg fun b hb => mul_nonneg (hs b) (sub_nonneg.2 (hω b hb))
          have hXmeas : ∀ q, Measurable (X q) := fun q => (hYm q.1.1 q.1.2 q.2).1.const_mul _
          have hXind : iIndepFun X μ :=
            hInd.comp (fun q x => c q.1 * x) (fun q => measurable_const.mul measurable_id)
          let g : Fin k × Fin B → ℝ := fun cell =>
            P.y cell.1 cell.2 * c cell + P.lam cell.1 cell.2 ^ 2 * c cell ^ 2 / 2
          have hmgfX : ∀ q, mgf (X q) μ 1 = Real.exp (g q.1) := by
            intro q
            simp only [X]
            rw [mgf_const_mul, mgf_gaussianReal (hYm q.1.1 q.1.2 q.2).2]
            simp only [g, mul_one]
            rfl
          have hmgf : mgf L μ 1 = Real.exp (Cst + ∑ q ∈ Q, g q.1) := by
            have hfun : (fun ω => ∑ q ∈ Q, X q ω) = ∑ q ∈ Q, X q := by
              funext ω; simp [Finset.sum_apply]
            simp only [L]
            rw [mgf_const_add, hfun, hXind.mgf_sum hXmeas Q, Real.exp_add, one_mul,
              Finset.prod_congr rfl (fun q _ => hmgfX q), ← Real.exp_sum]
          have hexp : Cst + ∑ q ∈ Q, g q.1 = ∑ b ∈ T, (s b * (Em (P.ib b) b - Em (M b) b)
              + s b ^ 2 * (V (P.ib b) b + V (M b) b) / 2) := by
            have h2 : ∑ q ∈ Q, g q.1 = ∑ cell, (N n cell.1 cell.2 : ℝ) * (P.y cell.1 cell.2 * c cell
                + P.lam cell.1 cell.2 ^ 2 * c cell ^ 2 / 2) := by
              rw [Finset.sum_finset_product Q Finset.univ (fun cell => Finset.range (N n cell.1 cell.2)) hQ]
              apply Finset.sum_congr rfl
              intro cell _
              simp [g, Finset.sum_const, Finset.card_range]
              ring
            rw [h2, key (fun x cell => (N n cell.1 cell.2 : ℝ) * (P.y cell.1 cell.2 * x
                + P.lam cell.1 cell.2 ^ 2 * x ^ 2 / 2)) (fun _ => by ring)]
            simp only [Cst]
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro b _
            simp only [Em, V]
            ring
          have hint : Integrable (fun ω => Real.exp (1 * L ω)) μ := by
            rw [← mgf_pos_iff, hmgf]; exact Real.exp_pos _
          have hch := measure_ge_le_exp_mul_mgf (X := L) (μ := μ) (t := 1) 0 zero_le_one hint
          rw [hmgf, hexp] at hch
          simp only [one_mul, mul_zero, Real.exp_zero] at hch
          calc μ _ ≤ μ {ω | 0 ≤ L ω} := measure_mono hsub
            _ = ENNReal.ofReal (μ.real {ω | 0 ≤ L ω}) := (ofReal_measureReal).symm
            _ ≤ _ := ENNReal.ofReal_le_ofReal hch
        subst hEmdef hVdef hDdef
        exact raw
      have lemB2 : ∀ (M : Fin B → Fin k) (T : Finset (Fin B)), (∀ b ∈ T, M b ≠ P.ib b) →
          ∀ r : ℝ, r < ∑ b ∈ T, P.G α (M b) b → ∀ᶠ n : ℕ in atTop,
          μ {ω | ∀ b ∈ T, staticMean P.lam pr N Y n (M b) b ω ≤ staticMean P.lam pr N Y n (P.ib b) b ω}
            ≤ ENNReal.ofReal (Real.exp (-((n : ℝ) * r))) := by
        intro M T hT r hr
        have hlam : ∀ j b, 0 < P.lam j b ^ 2 := fun j b => by have := P.lam_pos j b; positivity
        have hNr : ∀ j b, Tendsto (fun n : ℕ => (N n j b : ℝ)) atTop atTop := fun j b =>
          tendsto_natCast_atTop_atTop.comp (hNinf j b)
        have hD : ∀ j b, Tendsto (fun n : ℕ => D n j b) atTop atTop := by
          intro j b
          rw [hDdef]
          exact tendsto_atTop_add_const_left _ _ ((hNr j b).atTop_div_const (hlam j b))
        have hwN : ∀ j b, Tendsto (fun n : ℕ => (1 / P.lam j b ^ 2) / D n j b * (N n j b : ℝ))
            atTop (𝓝 1) := by
          intro j b
          have h : Tendsto (fun n : ℕ => 1 - pr.prec j b / D n j b) atTop (𝓝 (1 - 0)) :=
            tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop (hD j b))
          rw [sub_zero] at h
          apply h.congr'
          filter_upwards [(hD j b).eventually_gt_atTop 0] with n hn
          have hl := (hlam j b).ne'
          have hD' : D n j b = pr.prec j b + (N n j b : ℝ) / P.lam j b ^ 2 := by rw [hDdef]
          rw [hD'] at hn ⊢
          field_simp
          ring
        have hEm : ∀ j b, Tendsto (fun n : ℕ => Em n j b) atTop (𝓝 (P.y j b)) := by
          intro j b
          have h : Tendsto (fun n : ℕ => pr.prec j b * pr.mean j b / D n j b +
              (1 / P.lam j b ^ 2) / D n j b * (N n j b : ℝ) * P.y j b) atTop
              (𝓝 (0 + 1 * P.y j b)) :=
            (tendsto_const_nhds.div_atTop (hD j b)).add ((hwN j b).mul tendsto_const_nhds)
          rw [zero_add, one_mul] at h
          rw [hEmdef]; exact h
        have hV : ∀ j b, 0 < α j b → Tendsto (fun n : ℕ => (n : ℝ) * V n j b) atTop
            (𝓝 (P.lam j b ^ 2 / α j b)) := by
          intro j b hα
          have h : Tendsto (fun n : ℕ => ((1 / P.lam j b ^ 2) / D n j b * (N n j b : ℝ)) ^ 2 *
              P.lam j b ^ 2 * ((N n j b : ℝ) / n)⁻¹) atTop
              (𝓝 (1 ^ 2 * P.lam j b ^ 2 * (α j b)⁻¹)) :=
            (((hwN j b).pow 2).mul tendsto_const_nhds).mul ((hNratio j b).inv₀ hα.ne')
          rw [one_pow, one_mul, ← div_eq_mul_inv] at h
          apply h.congr'
          filter_upwards [(hNr j b).eventually_ge_atTop 1, Filter.eventually_ge_atTop 1] with n hn hn1
          have hN0 : (N n j b : ℝ) ≠ 0 := by positivity
          have hn0 : (n : ℝ) ≠ 0 := by have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
                                       positivity
          rw [hVdef]
          field_simp
        -- coefficients
        let pos : Fin B → Prop := fun b => 0 < α (M b) b ∧ 0 < α (P.ib b) b
        let δ : Fin B → ℝ := fun b => P.y (M b) b - P.y (P.ib b) b
        let v : Fin B → ℝ := fun b => P.lam (M b) b ^ 2 / α (M b) b + P.lam (P.ib b) b ^ 2 / α (P.ib b) b
        let c : Fin B → ℝ := fun b => if pos b then max (δ b) 0 / v b else 0
        have hc0 : ∀ b, 0 ≤ c b := by
          intro b
          simp only [c]
          split_ifs with h
          · have : 0 < v b := by
              have := hlam (M b) b; have := hlam (P.ib b) b
              have := h.1; have := h.2
              simp only [v]; positivity
            positivity
          · exact le_refl _
        have hterm : ∀ b ∈ T, Tendsto (fun n : ℕ => c b * (Em n (P.ib b) b - Em n (M b) b) +
            c b ^ 2 * ((n : ℝ) * V n (P.ib b) b + (n : ℝ) * V n (M b) b) / 2) atTop
            (𝓝 (-P.G α (M b) b)) := by
          intro b hb
          by_cases hp : pos b
          · have hδ : 0 < δ b := by
              simp only [δ]
              have := P.ib_spec b (M b) (hT b hb); linarith
            have hvpos : 0 < v b := by
              have := hlam (M b) b; have := hlam (P.ib b) b
              have := hp.1; have := hp.2
              simp only [v]; positivity
            have h := (tendsto_const_nhds (x := c b)).mul ((hEm (P.ib b) b).sub (hEm (M b) b))
              |>.add ((tendsto_const_nhds (x := c b ^ 2)).mul
                ((hV (P.ib b) b hp.2).add (hV (M b) b hp.1)) |>.div_const 2)
            have hval : c b * (P.y (P.ib b) b - P.y (M b) b) +
                c b ^ 2 * (P.lam (P.ib b) b ^ 2 / α (P.ib b) b + P.lam (M b) b ^ 2 / α (M b) b) / 2
                = -P.G α (M b) b := by
              have hp' : 0 < α (M b) b ∧ 0 < α (P.ib b) b := hp
              simp only [NonuniqueProblem.G, if_pos hp']
              simp only [c, if_pos hp, max_eq_left hδ.le]
              simp only [δ, v] at hvpos ⊢
              field_simp
              ring
            rw [← hval]; exact h
          · have hG : P.G α (M b) b = 0 := by
              have hp' : ¬ (0 < α (M b) b ∧ 0 < α (P.ib b) b) := hp
              simp only [NonuniqueProblem.G, if_neg hp']
            have hc : c b = 0 := by simp only [c, if_neg hp]
            simp only [hG, hc, neg_zero, zero_mul, zero_add, ne_eq, OfNat.ofNat_ne_zero,
              not_false_eq_true, zero_pow, zero_div]
            exact tendsto_const_nhds
        have hsum := tendsto_finsetSum T hterm
        rw [Finset.sum_neg_distrib] at hsum
        have hev := hsum.eventually (gt_mem_nhds (show -∑ b ∈ T, P.G α (M b) b < -r by linarith))
        filter_upwards [hev] with n hn
        refine le_trans (lemB1 n M T hT (fun b => (n : ℝ) * c b) (fun b => by
          have := hc0 b; positivity)) ?_
        apply ENNReal.ofReal_le_ofReal
        apply Real.exp_le_exp.2
        have heq : ∑ b ∈ T, ((n : ℝ) * c b * (Em n (P.ib b) b - Em n (M b) b) +
            ((n : ℝ) * c b) ^ 2 * (V n (P.ib b) b + V n (M b) b) / 2) =
            (n : ℝ) * ∑ b ∈ T, (c b * (Em n (P.ib b) b - Em n (M b) b) +
            c b ^ 2 * ((n : ℝ) * V n (P.ib b) b + (n : ℝ) * V n (M b) b) / 2) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun b _ => by ring)
        rw [heq]
        have : (0 : ℝ) ≤ n := by positivity
        nlinarith
      choose T hT using lemA
      set m := P.ldrLowerBound α with hm
      let Ev : (Fin B → Fin k) → ℕ → Set Ω := fun M n =>
        {ω | ∀ b ∈ T M, staticMean P.lam pr N Y n (M b) b ω ≤ staticMean P.lam pr N Y n (P.ib b) b ω}
      let bad : Finset (Fin B → Fin k) := Finset.univ.filter
        (fun M => MPBSelect.Supplement.mpbSet P.p M ≠ P.mpbSet)
      have hsub : ∀ n, P.falseSelectionEvent pr N Y n ⊆ ⋃ M ∈ bad, Ev M n := by
        intro n ω hω
        simp only [Set.mem_iUnion]
        refine ⟨P.mappingHat pr N Y n ω, ?_, ?_⟩
        · simpa [bad, NonuniqueProblem.falseSelectionEvent, NonuniqueProblem.mpbHat] using hω
        · intro b _
          have := (Classical.choose_spec (Finset.exists_min_image Finset.univ
            (fun i => staticMean P.lam pr N Y n i b ω)
            (by exact ⟨⟨0, lt_of_lt_of_le (by decide : 0 < 2) P.two_le_k⟩, Finset.mem_univ _⟩))).2
          exact this _ (Finset.mem_univ _)
      set K : ℝ := (Fintype.card (Fin B → Fin k) : ℝ) with hK
      have hK1 : 1 ≤ K := by
        have hk : 0 < k := lt_of_lt_of_le (by decide : 0 < 2) P.two_le_k
        haveI : Nonempty (Fin B → Fin k) := ⟨fun _ => ⟨0, hk⟩⟩
        rw [hK]; exact_mod_cast Fintype.card_pos
      have key : ∀ r : ℝ, (r : EReal) < m → ∀ᶠ n : ℕ in atTop,
          μ (P.falseSelectionEvent pr N Y n) ≤ ENNReal.ofReal (K * Real.exp (-((n : ℝ) * r))) := by
        intro r hr
        have hall : ∀ᶠ n : ℕ in atTop, ∀ M, M ∈ bad → μ (Ev M n) ≤ ENNReal.ofReal (Real.exp (-((n : ℝ) * r))) := by
          rw [Filter.eventually_all]
          intro M
          by_cases hMb : M ∈ bad
          · have hb : MPBSelect.Supplement.mpbSet P.p M ≠ P.mpbSet := (Finset.mem_filter.1 hMb).2
            obtain ⟨h1, h2⟩ := hT M hb
            have : r < ∑ b ∈ T M, P.G α (M b) b := by
              exact_mod_cast lt_of_lt_of_le hr h2
            filter_upwards [lemB2 M (T M) h1 r this] with n hn
            intro _; exact hn
          · exact Filter.Eventually.of_forall (fun n h => absurd h hMb)
        filter_upwards [hall] with n hn
        calc μ (P.falseSelectionEvent pr N Y n) ≤ μ (⋃ M ∈ bad, Ev M n) := measure_mono (hsub n)
          _ ≤ ∑ M ∈ bad, μ (Ev M n) := measure_biUnion_finset_le _ _
          _ ≤ ∑ M ∈ bad, ENNReal.ofReal (Real.exp (-((n : ℝ) * r))) := Finset.sum_le_sum hn
          _ = (bad.card : ENNReal) * ENNReal.ofReal (Real.exp (-((n : ℝ) * r))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (Fintype.card (Fin B → Fin k) : ENNReal) * ENNReal.ofReal (Real.exp (-((n : ℝ) * r))) := by
              gcongr; exact Finset.card_le_univ _
          _ = ENNReal.ofReal (K * Real.exp (-((n : ℝ) * r))) := by
              rw [ENNReal.ofReal_mul (by positivity), hK, ENNReal.ofReal_natCast]
      unfold eventLiminfRate
      refine le_of_forall_lt_imp_le_of_dense ?_
      intro c hc
      obtain ⟨r2, hcr2, hr2⟩ := EReal.lt_iff_exists_real_btwn.1 hc
      obtain ⟨r1, hcr1, hr12⟩ := EReal.lt_iff_exists_real_btwn.1 hcr2
      have hr12' : r1 < r2 := by exact_mod_cast hr12
      refine le_trans hcr1.le ?_
      refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
      have hlarge : ∀ᶠ n : ℕ in atTop, Real.log K ≤ (n : ℝ) * (r2 - r1) := by
        have : Tendsto (fun n : ℕ => (n : ℝ) * (r2 - r1)) atTop atTop :=
          Tendsto.atTop_mul_const (by linarith) tendsto_natCast_atTop_atTop
        exact this.eventually_ge_atTop _
      filter_upwards [key r2 hr2, hlarge, Filter.eventually_ge_atTop 1] with n hn hl hn1
      have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
      have hpos : 0 < K * Real.exp (-((n : ℝ) * r2)) := by positivity
      have hlog : ENNReal.log (μ (P.falseSelectionEvent pr N Y n)) ≤ ((Real.log K - n * r2 : ℝ) : EReal) := by
        calc ENNReal.log (μ (P.falseSelectionEvent pr N Y n))
            ≤ ENNReal.log (ENNReal.ofReal (K * Real.exp (-((n : ℝ) * r2)))) := ENNReal.log_le_log hn
          _ = ((Real.log K - n * r2 : ℝ) : EReal) := by
              rw [ENNReal.log_ofReal_of_pos hpos, Real.log_mul (by positivity) (by positivity),
                Real.log_exp]; congr 1
      unfold negLogProb
      rw [EReal.le_div_iff_mul_le (by exact_mod_cast hnpos) (EReal.natCast_ne_top n)]
      have h3 : ((r1 : ℝ) : EReal) * (n : EReal) = ((r1 * n : ℝ) : EReal) := by
        rw [EReal.coe_mul]; rfl
      rw [h3]
      have h4 : ((r1 * n : ℝ) : EReal) ≤ -((Real.log K - n * r2 : ℝ) : EReal) := by
        rw [← EReal.coe_neg]; exact_mod_cast (by nlinarith)
      exact le_trans h4 (EReal.neg_le_neg_iff.2 hlog)
