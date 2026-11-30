-- Prove2me | solution 1 for RankAssort.SimpleLearn.Supplement.lemma_4
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:18:16.465018+00:00
-- url     : https://prove2.me/submissions/2422bbdb-1061-4cd6-8e50-6d7d3b00788d

import Mathlib
import Definitions.hex_da.hex_16.Def_RankAssort_SimpleLearn_Model
import Definitions.hex_eb.hex_f8.Def_RankAssort_SimpleLearn_Supplement_Threshold
import Definitions.hex_7e.hex_2c.Def_RankAssort_SimpleLearn_Supplement_Revenue

open RankAssort
open RankAssort.SimpleLearn
open RankAssort.SimpleLearn.Supplement

open MeasureTheory

/-- Lemma 4 (p. 67). In the revenue model of §6 (zero bias, `rᵢ ≥ 0`, purchase law `φ`), for every
full ranking `π∗` and every (possibly partial) ranking `π̃`,
`E[R(π∗)] ≤ E[R(π̃)] + Σ_{r=1}^n E_t[Pr(C̄(r − 1, π̃) C_{π∗⁻¹(r)}(π∗) = 1) Σᵢ rᵢ φ_t(i)]`
(ranks 0-based in Lean). -/
theorem solution {n : ℕ} {Θ : Type*} [MeasurableSpace Θ] (D : Measure Θ)
    [IsProbabilityMeasure D] (τ : Θ → CustomerType n) (hτ : TypeMeasurable τ)
    (rev : Fin n → ℝ) (φ : Θ → Fin n → ℝ) (hmodel : IsRevenueModel τ rev φ)
    (piT piStar : List (Fin n)) (hT : piT.Nodup) (hs : piStar.Nodup)
    (hslen : piStar.length = n) :
    expRevenue D τ rev φ piStar ≤
      expRevenue D τ rev φ piT + ∑ r ∈ Finset.range n, revJointTerm D τ rev φ piT piStar r := by
        classical
        obtain ⟨hf, hrev, hφm, hφ0, hφ1⟩ := hmodel
        have hsplit : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (g : ι → Bool → ℝ),
            ∑ x : ι → Bool, ∏ i, g i (x i) = ∏ i, (g i true + g i false) := by
          intro ι _ _ g
          have := Fintype.prod_sum (fun i (b : Bool) => g i b)
          simpa [Fintype.sum_bool] using this.symm
        -- hook side
        have hhook : ∀ (θ : CustomerType n) (l : List (Fin n)), (∀ i S, θ.f i S = 0) →
            hookProb θ l = 1 - ∏ j, (1 - θ.p (windowGet θ l j)) := by
          intro θ l hf0
          unfold hookProb clickWeight
          simp only [hf0, add_zero]
          have htot := hsplit (fun j b => bern (θ.p (windowGet θ l j)) b)
          have hfilt : Finset.univ.filter (fun c : Fin (window θ l) → Bool => ¬ ∃ j, c j = true)
              = {fun _ => false} := by
            ext c; simp [funext_iff]
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun c : Fin (window θ l) → Bool => ∃ j, c j = true)] at htot
          rw [hfilt, Finset.sum_singleton] at htot
          simp only [bern, if_true, Bool.false_eq_true, if_false, add_sub_cancel,
            Finset.prod_const_one] at htot ⊢
          linarith
        have hcoup : ∀ (θ : CustomerType n) (l : List (Fin n)), l.Nodup →
            coupledProb θ (fun L => ∃ j, ∃ hj : j < l.length, j < θ.k ∧ L (l.get ⟨j, hj⟩) = true)
              = 1 - ∏ j, (1 - θ.p (windowGet θ l j)) := by
          intro θ l hl
          set S := Finset.univ.image (windowGet θ l) with hS
          have hinj : Function.Injective (windowGet θ l) := by
            intro a b hab
            have := List.nodup_iff_injective_get.mp hl hab
            exact Fin.ext (by simpa using congrArg Fin.val this)
          have hmemS : ∀ i, i ∈ S ↔ ∃ j, ∃ hj : j < l.length, j < θ.k ∧ l.get ⟨j, hj⟩ = i := by
            intro i
            simp only [hS, Finset.mem_image, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨j, rfl⟩
              exact ⟨j.1, lt_of_lt_of_le j.2 (min_le_right _ _), lt_of_lt_of_le j.2 (min_le_left _ _), rfl⟩
            · rintro ⟨j, hj, hjk, rfl⟩
              exact ⟨⟨j, lt_min hjk hj⟩, rfl⟩
          have hA : ∀ L : Fin n → Bool, (∃ j, ∃ hj : j < l.length, j < θ.k ∧ L (l.get ⟨j, hj⟩) = true)
              ↔ ∃ i ∈ S, L i = true := by
            intro L
            constructor
            · rintro ⟨j, hj, hjk, hL⟩
              exact ⟨_, (hmemS _).2 ⟨j, hj, hjk, rfl⟩, hL⟩
            · rintro ⟨i, hi, hL⟩
              obtain ⟨j, hj, hjk, rfl⟩ := (hmemS i).1 hi
              exact ⟨j, hj, hjk, hL⟩
          let g : Fin n → Bool → ℝ := fun i b =>
            if i ∈ S then (if b then 0 else 1 - θ.p i) else bern (θ.p i) b
          have htot := hsplit (fun i b => bern (θ.p i) b)
          have hnot := hsplit g
          have hpt : ∀ L : Fin n → Bool,
              (if (∃ j, ∃ hj : j < l.length, j < θ.k ∧ L (l.get ⟨j, hj⟩) = true)
                then likeWeight θ L else 0) = likeWeight θ L - ∏ i, g i (L i) := by
            intro L
            by_cases hAL : ∃ j, ∃ hj : j < l.length, j < θ.k ∧ L (l.get ⟨j, hj⟩) = true
            · rw [if_pos hAL]
              obtain ⟨i, hi, hLi⟩ := (hA L).1 hAL
              have : ∏ i, g i (L i) = 0 :=
                Finset.prod_eq_zero (Finset.mem_univ i) (by simp [g, hi, hLi])
              rw [this, sub_zero]
            · rw [if_neg hAL]
              have hall : ∀ i ∈ S, L i = false := by
                intro i hi
                by_contra h
                exact hAL ((hA L).2 ⟨i, hi, by simpa using h⟩)
              unfold likeWeight
              symm
              rw [sub_eq_zero]
              refine Finset.prod_congr rfl (fun i _ => ?_)
              by_cases hi : i ∈ S
              · simp [g, hi, hall i hi, bern]
              · simp [g, hi]
          unfold coupledProb
          beta_reduce
          rw [show (∑ L : Fin n → Bool, _) = ∑ L : Fin n → Bool, (likeWeight θ L - ∏ i, g i (L i)) from
            Finset.sum_congr rfl (fun L _ => by convert hpt L), Finset.sum_sub_distrib]
          unfold likeWeight
          rw [htot, hnot]
          have h1 : ∏ i, (bern (θ.p i) true + bern (θ.p i) false) = 1 := by
            simp [bern]
          have h2 : ∏ i, (g i true + g i false) = ∏ i ∈ S, (1 - θ.p i) := by
            rw [← Finset.prod_ite_mem_eq S]
            refine Finset.prod_congr rfl (fun i _ => ?_)
            by_cases hi : i ∈ S
            · simp [g, hi]
            · simp [g, hi, bern]
          rw [h1, h2, hS, Finset.prod_image (fun a _ b _ h => hinj h)]
        have hlw0 : ∀ (θ : CustomerType n) (L : Fin n → Bool), 0 ≤ likeWeight θ L := by
          intro θ L
          unfold likeWeight
          refine Finset.prod_nonneg (fun i _ => ?_)
          unfold bern
          split_ifs
          · exact θ.p_nonneg i
          · linarith [θ.p_le_one i]
        have hlw1 : ∀ (θ : CustomerType n), ∑ L, likeWeight θ L = 1 := by
          intro θ
          unfold likeWeight
          rw [hsplit (fun i b => bern (θ.p i) b)]
          simp [bern]
        have hb01 : ∀ (θ : CustomerType n) (E : (Fin n → Bool) → Prop),
            0 ≤ coupledProb θ E ∧ coupledProb θ E ≤ 1 := by
          intro θ E
          unfold coupledProb
          constructor
          · exact Finset.sum_nonneg (fun L _ => by split_ifs; exacts [hlw0 θ L, le_rfl])
          · rw [← hlw1 θ]
            exact Finset.sum_le_sum (fun L _ => by split_ifs; exacts [le_rfl, hlw0 θ L])
        have hmeasCP : ∀ E : ℕ → (Fin n → Bool) → Prop,
            Measurable (fun θ => coupledProb (τ θ) (fun L => E (τ θ).k L)) := by
          intro E
          unfold coupledProb
          refine Finset.measurable_sum _ (fun L _ => ?_)
          refine Measurable.ite ?_ ?_ measurable_const
          · exact hτ.2.2 (MeasurableSet.of_discrete (s := {m | E m L}))
          · unfold likeWeight
            refine Finset.measurable_prod _ (fun i _ => ?_)
            unfold bern
            cases L i
            · simpa using (hτ.1 i).const_sub 1
            · simpa using hτ.1 i
        have hw : ∀ θ, 0 ≤ revWeight rev φ θ ∧ revWeight rev φ θ ≤ ∑ i, rev i := by
          intro θ
          unfold revWeight
          constructor
          · exact Finset.sum_nonneg (fun i _ => mul_nonneg (hrev i) (hφ0 θ i))
          · refine Finset.sum_le_sum (fun i _ => ?_)
            have : φ θ i ≤ 1 := le_trans
              (Finset.single_le_sum (fun j _ => hφ0 θ j) (Finset.mem_univ i)) (hφ1 θ)
            nlinarith [hrev i, hφ0 θ i]
        have hwm : Measurable (revWeight rev φ) := by
          unfold revWeight
          exact Finset.measurable_sum _ (fun i _ => measurable_const.mul (hφm i))
        have hint : ∀ g : Θ → ℝ, Measurable g → (∀ θ, 0 ≤ g θ ∧ g θ ≤ 1) →
            Integrable (fun θ => g θ * revWeight rev φ θ) D := by
          intro g hg hg01
          refine Integrable.mono' (integrable_const (∑ i, rev i)) (hg.mul hwm).aestronglyMeasurable
            (ae_of_all _ (fun θ => ?_))
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hg01 θ).1 (hw θ).1)]
          exact le_trans (mul_le_of_le_one_left (hw θ).1 (hg01 θ).2) (hw θ).2
        have hHk : ∀ l : List (Fin n), l.Nodup → ∀ θ, hookProb (τ θ) l =
            coupledProb (τ θ) (fun L => ∃ j, ∃ hj : j < l.length, j < (τ θ).k ∧
              L (l.get ⟨j, hj⟩) = true) := by
          intro l hl θ
          rw [hhook _ _ (hf θ)]
          exact (hcoup _ _ hl).symm
        have hHm : ∀ l : List (Fin n), l.Nodup → Measurable (fun θ => hookProb (τ θ) l) := by
          intro l hl
          have := hmeasCP (fun m L => ∃ j, ∃ hj : j < l.length, j < m ∧ L (l.get ⟨j, hj⟩) = true)
          simpa only [← hHk l hl] using this
        have hH01 : ∀ l : List (Fin n), l.Nodup → ∀ θ, 0 ≤ hookProb (τ θ) l ∧ hookProb (τ θ) l ≤ 1 := by
          intro l hl θ
          rw [hHk l hl θ]
          exact hb01 _ _
        have hE : ∀ r, Measurable fun θ =>
            coupledProb (τ θ) (fun L => noClickTop (τ θ) piT r L ∧ clicksAt (τ θ) piStar r L) :=
          fun r => hmeasCP (fun m L => (∀ j (hj : j < piT.length), j < r → j < m →
            L (piT.get ⟨j, hj⟩) = false) ∧ ∃ hr : r < piStar.length, r < m ∧
              L (piStar.get ⟨r, hr⟩) = true)
        have hEi : ∀ r, Integrable (fun θ =>
            coupledProb (τ θ) (fun L => noClickTop (τ θ) piT r L ∧ clicksAt (τ θ) piStar r L) *
              revWeight rev φ θ) D :=
          fun r => hint _ (hE r) (fun θ => hb01 _ _)
        unfold expRevenue revJointTerm
        rw [← integral_finsetSum _ (fun r _ => hEi r),
          ← integral_add (hint _ (hHm piT hT) (hH01 piT hT)) (integrable_finsetSum _ (fun r _ => hEi r))]
        refine integral_mono (hint _ (hHm piStar hs) (hH01 piStar hs))
          ((hint _ (hHm piT hT) (hH01 piT hT)).add (integrable_finsetSum _ (fun r _ => hEi r)))
          (fun θ => ?_)
        simp only
        rw [hHk piStar hs θ, hHk piT hT θ, ← Finset.sum_mul, ← add_mul]
        refine mul_le_mul_of_nonneg_right ?_ (hw θ).1
        unfold coupledProb
        rw [Finset.sum_comm, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum (fun L _ => ?_)
        have hnn : ∀ (P : Prop) (inst : Decidable P),
            0 ≤ @ite _ P inst (likeWeight (τ θ) L) 0 := by
          intro P _
          split_ifs
          exacts [hlw0 _ L, le_rfl]
        by_cases h1 : ∃ j, ∃ hj : j < piStar.length, j < (τ θ).k ∧ L (piStar.get ⟨j, hj⟩) = true
        · by_cases h2 : ∃ j, ∃ hj : j < piT.length, j < (τ θ).k ∧ L (piT.get ⟨j, hj⟩) = true
          · rw [if_pos h1, if_pos h2]
            exact le_add_of_nonneg_right (Finset.sum_nonneg (fun r _ => hnn _ _))
          · rw [if_pos h1, if_neg h2, zero_add]
            obtain ⟨j, hj, hjk, hL⟩ := h1
            have hjmem : j ∈ Finset.range n := Finset.mem_range.2 (hslen ▸ hj)
            have hEj : noClickTop (τ θ) piT j L ∧ clicksAt (τ θ) piStar j L := by
              refine ⟨fun j' hj' _ hk' => ?_, ⟨hj, hjk, hL⟩⟩
              by_contra hc
              exact h2 ⟨j', hj', hk', by simpa using hc⟩
            refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun r _ => hnn _ _) hjmem)
            dsimp only
            rw [if_pos hEj]
        · rw [if_neg h1]
          exact add_nonneg (hnn _ _) (Finset.sum_nonneg (fun r _ => hnn _ _))
