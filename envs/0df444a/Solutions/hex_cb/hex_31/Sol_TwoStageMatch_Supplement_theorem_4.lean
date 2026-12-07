-- Prove2me | solution 1 for TwoStageMatch.Supplement.theorem_4
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T01:07:57.989649+00:00
-- url     : https://prove2.me/submissions/5f8e428a-1d36-4743-8350-060537415a69

import Mathlib
import Definitions.hex_d1.hex_9a.Def_TwoStageMatch_Supplement_Algorithm3

open MeasureTheory

universe u

open TwoStageMatch
open TwoStageMatch.Supplement

/-- **Theorem 4** (Feng, Niazadeh & Saberi, arXiv:2210.11648v1, p.26; proof pp.26–27).
`Γ_matching-pricing(Algorithm 3, OPT_offline-MP) ≥ 1/2`, and no other matching/pricing policy can
obtain a better competitive ratio against `OPT_offline-MP`.

* (a) On every joint matching/pricing instance whose second-stage value laws are atomless with
  finite mean, every run of Algorithm 3 has expected market efficiency at least
  `(1/2) · OPT_offline-MP`.
* (b) For every `δ > 0` there is such an instance with `OPT_offline-MP > 0` on which every
  matching/pricing policy, deterministic or randomized, has expected market efficiency at most
  `(1/2 + δ) · OPT_offline-MP`.

**Formalization Note.** `Γ ≥ 1/2` is stated per instance (`ALG ≥ OPT/2` on every instance), which
is the minimum of Definition 3 over the instances with `OPT > 0`. Clause (b) gives one instance
that defeats every policy at once, which implies that every policy has ratio at most `1/2`. A
randomized policy is a probability space `(Ω, μ)` and a deterministic policy `π ω` for each
outcome, independent of the values; its efficiency is `∫ (π ω).efficiency dμ`. -/
theorem solution :
    (∀ {D₁ D₂ S : Type u} [Fintype D₁] [Fintype D₂] [Fintype S]
      [DecidableEq D₁] [DecidableEq D₂] [DecidableEq S] (I : MPInstance D₁ D₂ S),
        I.Regular → ∀ r : Run3 I, (1 / 2 : ℝ) * optOfflineMP I ≤ r.efficiency) ∧
    (∀ δ : ℝ, 0 < δ → ∃ (n₁ n₂ m : ℕ) (I : MPInstance (Fin n₁) (Fin n₂) (Fin m)),
      I.Regular ∧ 0 < optOfflineMP I ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (π : Ω → DetPolicy I),
        ∫ ω, (π ω).efficiency ∂μ ≤ (1 / 2 + δ) * optOfflineMP I) := by
          constructor
          · intro D₁ D₂ S _ _ _ _ _ _ I hreg r
            have L1 : ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ],
                μ (Set.Iio 0) = 0 → ∀ (y : ℝ), 0 < y → y ≤ 1 →
                (μ (Set.Ici (threshold μ y))).toReal = y ∧ 0 ≤ threshold μ y := by
              intro μ _ _ hneg y hy0 hy1
              set s : Set ℝ := {t : ℝ | y ≤ (μ (Set.Ioi t)).toReal} with hs
              have hT : threshold μ y = sSup s := rfl
              -- for t < 0, μ (Ioi t) = 1
              have hneg1 : ∀ t < (0:ℝ), μ (Set.Ioi t) = 1 := by
                intro t ht
                have h1 : μ (Set.Iic t) = 0 := measure_mono_null (fun x hx => by
                  simp only [Set.mem_Iic] at hx; simp only [Set.mem_Iio]; linarith) hneg
                rw [← Set.compl_Iic, prob_compl_eq_one_sub measurableSet_Iic, h1]; simp
              have hmem : ∀ t < (0:ℝ), t ∈ s := by
                intro t ht; simp only [hs, Set.mem_setOf_eq, hneg1 t ht]; simpa using hy1
              -- bounded above
              have hlim : ∃ n : ℕ, (μ (Set.Ioi (n:ℝ))).toReal < y := by
                have htend := tendsto_measure_iInter_atTop (μ := μ) (s := fun n : ℕ => Set.Ioi (n:ℝ))
                  (fun n => measurableSet_Ioi.nullMeasurableSet)
                  (fun m n hmn => Set.Ioi_subset_Ioi (by exact_mod_cast hmn)) ⟨0, measure_ne_top _ _⟩
                have hempty : (⋂ n : ℕ, Set.Ioi (n:ℝ)) = ∅ := by
                  ext x; simp only [Set.mem_iInter, Set.mem_Ioi, Set.mem_empty_iff_false, iff_false, not_forall,
                    not_lt]
                  obtain ⟨n, hn⟩ := exists_nat_ge x; exact ⟨n, hn⟩
                rw [hempty, measure_empty] at htend
                have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htend
                simp only [ENNReal.toReal_zero] at this
                obtain ⟨n, hn⟩ := (this.eventually (gt_mem_nhds hy0)).exists
                exact ⟨n, hn⟩
              obtain ⟨n, hn⟩ := hlim
              have hbdd : BddAbove s := by
                refine ⟨n, fun t ht => ?_⟩
                by_contra hlt; push_neg at hlt
                have : (μ (Set.Ioi t)).toReal ≤ (μ (Set.Ioi (n:ℝ))).toReal :=
                  ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.Ioi_subset_Ioi hlt.le))
                simp only [hs, Set.mem_setOf_eq] at ht; linarith
              have hne : s.Nonempty := ⟨-1, hmem _ (by norm_num)⟩
              have hT0 : 0 ≤ threshold μ y := by
                rw [hT]
                by_contra h; push_neg at h
                have h2 : sSup s / 2 ∈ s := hmem _ (by linarith)
                have := le_csSup hbdd h2
                linarith
              refine ⟨?_, hT0⟩
              set T := threshold μ y with hTdef
              -- lower bound: μ (Ioi t) ≥ y for all t < T
              have hlow : ∀ t < T, y ≤ (μ (Set.Ioi t)).toReal := by
                intro t ht
                obtain ⟨s', hs', hts'⟩ := exists_lt_of_lt_csSup hne (hT ▸ ht)
                have : (μ (Set.Ioi s')).toReal ≤ (μ (Set.Ioi t)).toReal :=
                  ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.Ioi_subset_Ioi hts'.le))
                simp only [hs, Set.mem_setOf_eq] at hs'; linarith
              have hup : ∀ t, T < t → (μ (Set.Ioi t)).toReal < y := by
                intro t ht
                by_contra h; push_neg at h
                have := le_csSup hbdd (show t ∈ s from h)
                rw [← hT] at this; linarith
              have hIci : μ (Set.Ici T) = μ (Set.Ioi T) := (measure_congr Ioi_ae_eq_Ici).symm
              -- μ (Ici T) ≥ y
              have hge : y ≤ (μ (Set.Ici T)).toReal := by
                have hI : Set.Ici T = ⋂ n : ℕ, Set.Ioi (T - 1 / ((n:ℝ) + 1)) := by
                  ext z; simp only [Set.mem_Ici, Set.mem_iInter, Set.mem_Ioi]
                  constructor
                  · intro hz n; have : 0 < 1 / ((n:ℝ) + 1) := by positivity
                    linarith
                  · intro h; by_contra hz; push_neg at hz
                    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hz)
                    have := h n; linarith
                have htend := tendsto_measure_iInter_atTop (μ := μ)
                  (s := fun n : ℕ => Set.Ioi (T - 1 / ((n:ℝ) + 1)))
                  (fun n => measurableSet_Ioi.nullMeasurableSet)
                  (fun m n hmn => Set.Ioi_subset_Ioi (by
                    have : (m:ℝ) + 1 ≤ (n:ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
                    have h1 : 1 / ((n:ℝ) + 1) ≤ 1 / ((m:ℝ) + 1) := one_div_le_one_div_of_le (by positivity) this
                    linarith)) ⟨0, measure_ne_top _ _⟩
                rw [← hI] at htend
                have := (ENNReal.tendsto_toReal (measure_ne_top μ (Set.Ici T))).comp htend
                refine ge_of_tendsto this (Filter.Eventually.of_forall fun n => ?_)
                simp only [Function.comp_apply]
                exact hlow _ (by have : 0 < 1 / ((n:ℝ) + 1) := by positivity
                                 linarith)
              have hle : (μ (Set.Ioi T)).toReal ≤ y := by
                have hI : Set.Ioi T = ⋃ n : ℕ, Set.Ioi (T + 1 / ((n:ℝ) + 1)) := by
                  ext z; simp only [Set.mem_iUnion, Set.mem_Ioi]
                  constructor
                  · intro hz
                    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hz)
                    exact ⟨n, by linarith⟩
                  · rintro ⟨n, hn⟩; have : 0 < 1 / ((n:ℝ) + 1) := by positivity
                    linarith
                have htend := tendsto_measure_iUnion_atTop (μ := μ)
                  (s := fun n : ℕ => Set.Ioi (T + 1 / ((n:ℝ) + 1)))
                  (fun m n hmn => Set.Ioi_subset_Ioi (by
                    have : (m:ℝ) + 1 ≤ (n:ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
                    have h1 : 1 / ((n:ℝ) + 1) ≤ 1 / ((m:ℝ) + 1) := one_div_le_one_div_of_le (by positivity) this
                    linarith))
                rw [← hI] at htend
                have := (ENNReal.tendsto_toReal (measure_ne_top μ (Set.Ioi T))).comp htend
                refine le_of_tendsto this (Filter.Eventually.of_forall fun n => ?_)
                simp only [Function.comp_apply]
                exact (hup _ (by have : 0 < 1 / ((n:ℝ) + 1) := by positivity
                                 linarith)).le
              rw [hIci] at hge ⊢
              linarith
            have L2 : ∀ (x : D₁ ⊕ D₂ → S → ℝ) (a : D₁ → ℝ) (w : S → ℝ) (R : S → ℝ)
                (hx0 : ∀ d j, 0 ≤ x d j),
                ∀ (l : List D₁) (θ : S → ℝ) (ρ : Finset ((D₁ ⊕ D₂) × S) → ℝ),
                (∀ j, θ j + (l.map fun i => x (Sum.inl i) j).sum < 2) →
                ∑ M, simDist x l θ ρ M *
                  (∑ e ∈ M, Sum.elim a (fun _ => 0) e.1 + weight w M +
                    ∑ j ∈ Finset.univ \ matchedSupply M,
                      R j / (2 - (θ j + (l.map fun i => x (Sum.inl i) j).sum))) =
                ∑ M, ρ M *
                  (∑ e ∈ M, Sum.elim a (fun _ => 0) e.1 + weight w M +
                    ∑ j ∈ Finset.univ \ matchedSupply M,
                      ((l.map fun i => (a i + w j) * x (Sum.inl i) j).sum + R j) / (2 - θ j)) := by
              intro x a w R hx0
              intro l
              induction l with
              | nil =>
                intro θ ρ _
                simp [simDist]
              | cons i l ih =>
                intro θ ρ hθ
                simp only [simDist]
                have hθ' : ∀ j, (θ j + x (Sum.inl i) j) + (l.map fun i => x (Sum.inl i) j).sum < 2 := by
                  intro j; have := hθ j; simp only [List.map_cons, List.sum_cons] at this; linarith
                have e : ∀ j, θ j + (List.map (fun i => x (Sum.inl i) j) (i :: l)).sum =
                    (θ j + x (Sum.inl i) j) + (List.map (fun i => x (Sum.inl i) j) l).sum := by
                  intro j; simp only [List.map_cons, List.sum_cons]; ring
                simp_rw [e]
                have ih' := ih (fun j => θ j + x (Sum.inl i) j) (fun M' => ∑ M, ρ M * simTrans x θ i M M') hθ'
                simp only at ih'
                rw [ih']
                simp only [List.map_cons, List.sum_cons]
                -- swap sums
                simp_rw [Finset.sum_mul]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun M _ => ?_
                simp_rw [mul_assoc, ← Finset.mul_sum]
                congr 1
                -- the key one-step identity
                set Ψ' : Finset ((D₁ ⊕ D₂) × S) → ℝ := fun M' =>
                  ∑ e ∈ M', Sum.elim a (fun _ => 0) e.1 + weight w M' +
                      ∑ j ∈ Finset.univ \ matchedSupply M',
                        ((l.map fun i => (a i + w j) * x (Sum.inl i) j).sum + R j) /
                          (2 - (θ j + x (Sum.inl i) j)) with hΨ'
                have hpos : ∀ j, 0 < 2 - θ j := by
                  intro j
                  have h1 := hθ j
                  have : 0 ≤ (List.map (fun i => x (Sum.inl i) j) (i :: l)).sum :=
                    List.sum_nonneg (by intro z hz; simp only [List.mem_map] at hz
                                        obtain ⟨k, _, rfl⟩ := hz; exact hx0 _ _)
                  linarith
                have hpos' : ∀ j, 0 < 2 - (θ j + x (Sum.inl i) j) := by
                  intro j
                  have h1 := hθ' j
                  have : 0 ≤ (List.map (fun i => x (Sum.inl i) j) l).sum :=
                    List.sum_nonneg (by intro z hz; simp only [List.mem_map] at hz
                                        obtain ⟨k, _, rfl⟩ := hz; exact hx0 _ _)
                  linarith
                set r : S → ℝ := fun j => x (Sum.inl i) j / (2 - θ j) with hr
                have hsplit : ∀ M', simTrans x θ i M M' =
                    (if M' = M then 1 - ∑ j ∈ Finset.univ \ matchedSupply M, r j else 0) +
                    ∑ j ∈ Finset.univ \ matchedSupply M,
                      (if M' = insert (Sum.inl i, j) M then r j else 0) := by
                  intro M'
                  have hstay : ∑ j, (if j ∈ matchedSupply M then 0 else x (Sum.inl i) j / (2 - θ j)) =
                      ∑ j ∈ Finset.univ \ matchedSupply M, r j := by
                    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
                    apply Finset.sum_congr _ (fun _ _ => rfl)
                    ext j; simp
                  have hmove : ∑ j, (if j ∉ matchedSupply M ∧ M' = insert (Sum.inl i, j) M then
                        x (Sum.inl i) j / (2 - θ j) else 0) =
                      ∑ j ∈ Finset.univ \ matchedSupply M,
                        (if M' = insert (Sum.inl i, j) M then r j else 0) := by
                    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => j ∈ matchedSupply M)]
                    rw [Finset.sum_eq_zero (fun j hj => by
                      simp only [Finset.mem_filter] at hj; simp [hj.2]), zero_add]
                    apply Finset.sum_congr (by ext j; simp)
                    intro j hj
                    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hj
                    simp [hj, hr]
                  unfold simTrans
                  by_cases hM : M' = M
                  · rw [if_pos hM, if_pos hM, hstay]
                    rw [Finset.sum_eq_zero (s := Finset.univ \ matchedSupply M)
                      (f := fun j => if M' = insert (Sum.inl i, j) M then r j else 0) (fun j hj => by
                      rw [if_neg]; intro h; rw [hM] at h
                      have : (Sum.inl i, j) ∈ M := by rw [h]; exact Finset.mem_insert_self _ _
                      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hj
                      exact hj (Finset.mem_image.mpr ⟨_, this, rfl⟩))]
                    ring
                  · rw [if_neg hM, if_neg hM, hmove, zero_add]
                have hstep : ∀ Φ : Finset ((D₁ ⊕ D₂) × S) → ℝ, ∑ M', simTrans x θ i M M' * Φ M' =
                    (1 - ∑ j ∈ Finset.univ \ matchedSupply M, r j) * Φ M +
                      ∑ j ∈ Finset.univ \ matchedSupply M, r j * Φ (insert (Sum.inl i, j) M) := by
                  intro Φ
                  simp_rw [hsplit, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
                  rw [Finset.sum_comm]
                  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
                set T' : S → ℝ := fun j => ((l.map fun i => (a i + w j) * x (Sum.inl i) j).sum + R j) /
                  (2 - (θ j + x (Sum.inl i) j)) with hT'
                have hins : ∀ j ∈ Finset.univ \ matchedSupply M,
                    Ψ' (insert (Sum.inl i, j) M) = Ψ' M + a i + w j - T' j := by
                  intro j hj
                  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hj
                  have hnot : (Sum.inl i, j) ∉ M := fun h => hj (Finset.mem_image.mpr ⟨_, h, rfl⟩)
                  have hms : matchedSupply (insert (Sum.inl i, j) M) = insert j (matchedSupply M) := by
                    simp [matchedSupply, Finset.image_insert]
                  simp only [hΨ', hT', hms, Finset.sum_insert hnot, weight, Finset.sum_insert hj,
                    Finset.sdiff_insert]
                  rw [← Finset.add_sum_erase (Finset.univ \ matchedSupply M) _
                    (by simpa using hj : j ∈ Finset.univ \ matchedSupply M)]
                  simp only [Sum.elim_inl]
                  ring
                have hΨM : Ψ' M = (∑ e ∈ M, Sum.elim a (fun _ => 0) e.1 + weight w M) +
                    ∑ j ∈ Finset.univ \ matchedSupply M, T' j := rfl
                have key : ∀ j ∈ Finset.univ \ matchedSupply M, ((a i + w j) * x (Sum.inl i) j +
                      (l.map fun i => (a i + w j) * x (Sum.inl i) j).sum + R j) / (2 - θ j) =
                    (1 - r j) * T' j + r j * (a i + w j) := by
                  intro j _
                  have h1 := (hpos j).ne'
                  have h2 := (hpos' j).ne'
                  simp only [hr, hT']
                  field_simp
                  ring
                have alg : ∀ (s : Finset S) (B a' : ℝ) (w' r T : S → ℝ),
                    (1 - ∑ j ∈ s, r j) * (B + ∑ j ∈ s, T j) + ∑ j ∈ s, r j * (B + ∑ j ∈ s, T j + a' + w' j - T j)
                      = B + ∑ j ∈ s, ((1 - r j) * T j + r j * (a' + w' j)) := by
                  intro s B a' w' r T
                  simp only [mul_add, mul_sub, sub_mul, one_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
                    ← Finset.sum_mul, ← Finset.mul_sum]
                  ring
                change ∑ M', simTrans x θ i M M' * Ψ' M' = _
                rw [hstep Ψ', Finset.sum_congr (f := fun j => r j * Ψ' (insert (Sum.inl i, j) M)) rfl
                  (fun j hj => by rw [hins j hj]), hΨM,
                  Finset.sum_congr (f := fun j => ((a i + w j) * x (Sum.inl i) j +
                      (l.map fun i => (a i + w j) * x (Sum.inl i) j).sum + R j) / (2 - θ j)) rfl key]
                linear_combination alg (Finset.univ \ matchedSupply M)
                  (∑ e ∈ M, Sum.elim a (fun _ => 0) e.1 + weight w M) (a i) w r T'
            have L2b : ∀ (x : D₁ ⊕ D₂ → S → ℝ) (hx0 : ∀ d j, 0 ≤ x d j)
                (hrow : ∀ i : D₁, ∑ j, x (Sum.inl i) j ≤ 1),
                ∀ (l : List D₁) (θ : S → ℝ) (ρ : Finset ((D₁ ⊕ D₂) × S) → ℝ), (∀ M, 0 ≤ ρ M) →
                (∀ j, θ j + (l.map fun i => x (Sum.inl i) j).sum ≤ 1) → ∀ M, 0 ≤ simDist x l θ ρ M := by
              intro x hx0 hrow
              intro l
              induction l with
              | nil => intro θ ρ hρ _ M; simpa [simDist] using hρ M
              | cons i l ih =>
                intro θ ρ hρ hθ M
                simp only [simDist]
                have hsum0 : ∀ j, 0 ≤ (l.map fun i => x (Sum.inl i) j).sum := fun j =>
                  List.sum_nonneg (by intro z hz; simp only [List.mem_map] at hz
                                      obtain ⟨k, _, rfl⟩ := hz; exact hx0 _ _)
                have hθ1 : ∀ j, θ j ≤ 1 - x (Sum.inl i) j := by
                  intro j; have := hθ j; have := hsum0 j
                  simp only [List.map_cons, List.sum_cons] at *; linarith
                refine ih _ _ (fun M' => Finset.sum_nonneg fun M _ => mul_nonneg (hρ M) ?_) (fun j => by
                  have := hθ j; simp only [List.map_cons, List.sum_cons] at this; linarith) M
                have hq : ∀ j, 0 ≤ x (Sum.inl i) j / (2 - θ j) ∧ x (Sum.inl i) j / (2 - θ j) ≤ x (Sum.inl i) j := by
                  intro j
                  have h1 : 1 ≤ 2 - θ j := by have := hθ1 j; have := hx0 (Sum.inl i) j; linarith
                  exact ⟨div_nonneg (hx0 _ _) (by linarith), div_le_self (hx0 _ _) h1⟩
                unfold simTrans
                split_ifs
                · have : ∑ j, (if j ∈ matchedSupply M then 0 else x (Sum.inl i) j / (2 - θ j)) ≤ 1 := by
                    refine le_trans (Finset.sum_le_sum fun j _ => ?_) (hrow i)
                    split_ifs
                    · exact hx0 _ _
                    · exact (hq j).2
                  linarith
                · exact Finset.sum_nonneg fun j _ => by split_ifs <;> [exact (hq j).1; exact le_rfl]
            have L3 : ∀ (E : D₁ ⊕ D₂ → S → Prop) (w : S → ℝ) (c : D₂ → ℝ) (π : D₂ → ℝ)
                (x : D₁ ⊕ D₂ → S → ℝ) (φ : S → ℝ)
                (hx0 : ∀ d j, 0 ≤ x d j) (hxE : ∀ d j, x d j ≠ 0 → E d j)
                (hπ : ∀ k, ∑ j, x (Sum.inr k) j ≤ π k) (hπ1 : ∀ k, π k ≤ 1)
                (hφ0 : ∀ j, 0 ≤ φ j) (hφ1 : ∀ j, φ j + ∑ k, x (Sum.inr k) j ≤ 1) (Y : Finset S),
                ∑ j ∈ Y, ∑ k, (c k + w j) * x (Sum.inr k) j / (2 - φ j) ≤
                  ∑ A : Finset D₂, (∏ k, if k ∈ A then π k else 1 - π k) *
                    maxVWMatch E (Sum.elim (fun _ => 0) c) w (secondStage A) Y := by
              intro E w c π x φ hx0 hxE hπ hπ1 hφ0 hφ1 Y
              have hπ0 : ∀ k, 0 ≤ π k := fun k =>
                (Finset.sum_nonneg fun j _ => hx0 (Sum.inr k) j).trans (hπ k)
              set P : Finset D₂ → ℝ := fun A => ∏ k, if k ∈ A then π k else 1 - π k with hP
              have hP0 : ∀ A, 0 ≤ P A := by
                intro A
                apply Finset.prod_nonneg
                intro k _
                split_ifs
                · exact hπ0 k
                · linarith [hπ1 k]
              have hPsum : ∑ A, P A = 1 := by
                have h := Finset.prod_add π (fun k => 1 - π k) (Finset.univ : Finset D₂)
                simp only [add_sub_cancel, Finset.prod_const_one, Finset.powerset_univ] at h
                rw [h]
                apply Finset.sum_congr rfl
                intro A _
                simp only [hP]
                rw [Finset.prod_ite]
                congr 2
                · ext k; simp
                · ext k; simp
              have hPdec : ∀ (i : D₂) (A : Finset D₂), P A = (if i ∈ A then π i else 1 - π i) *
                  ∏ k ∈ Finset.univ.erase i, (if k ∈ A then π k else 1 - π k) := fun i A =>
                (Finset.mul_prod_erase Finset.univ (fun k => if k ∈ A then π k else 1 - π k)
                  (Finset.mem_univ i)).symm
              have hQins : ∀ (i : D₂) (A : Finset D₂), ∏ k ∈ Finset.univ.erase i, (if k ∈ insert i A then π k else 1 - π k) =
                  ∏ k ∈ Finset.univ.erase i, (if k ∈ A then π k else 1 - π k) := by
                intro i A
                apply Finset.prod_congr rfl
                intro k hk
                have : k ≠ i := Finset.ne_of_mem_erase hk
                simp [Finset.mem_insert, this]
              have hQers : ∀ (i : D₂) (A : Finset D₂), ∏ k ∈ Finset.univ.erase i, (if k ∈ A.erase i then π k else 1 - π k) =
                  ∏ k ∈ Finset.univ.erase i, (if k ∈ A then π k else 1 - π k) := by
                intro i A
                apply Finset.prod_congr rfl
                intro k hk
                have : k ≠ i := Finset.ne_of_mem_erase hk
                simp [Finset.mem_erase, this]
              have hind : ∀ (i : D₂) (f : Finset D₂ → ℝ), (∀ A, f (insert i A) = f (A.erase i)) →
                  ∑ A, P A * (if i ∈ A then f A else 0) = π i * ∑ A, P A * f A := by
                intro i f hf
                have hf1 : ∀ A, i ∉ A → f (insert i A) = f A := fun A h => by
                  rw [hf, Finset.erase_eq_of_notMem h]
                have hf2 : ∀ A, i ∈ A → f (A.erase i) = f A := fun A h => by
                  have := hf (A.erase i)
                  rw [Finset.insert_erase h, Finset.erase_eq_of_notMem (Finset.notMem_erase i A)] at this
                  exact this.symm
                rw [Finset.mul_sum, ← sub_eq_zero, ← Finset.sum_sub_distrib]
                refine Finset.sum_involution (fun A _ => if i ∈ A then A.erase i else insert i A) ?_ ?_ ?_ ?_
                · intro A _
                  by_cases hA : i ∈ A
                  · have hn : i ∉ A.erase i := Finset.notMem_erase i A
                    simp only [hA, if_true, hn, if_false]
                    rw [hPdec i A, hPdec i (A.erase i), hQers, hf2 A hA]
                    simp only [hA, hn, if_true, if_false]
                    ring
                  · have hn : i ∈ insert i A := Finset.mem_insert_self i A
                    simp only [hA, if_false, hn, if_true]
                    rw [hPdec i A, hPdec i (insert i A), hQins, hf1 A hA]
                    simp only [hA, hn, if_true, if_false]
                    ring
                · intro A _ _
                  by_cases hA : i ∈ A
                  · simp only [hA, if_true]
                    intro h
                    have := Finset.notMem_erase i A
                    rw [h] at this
                    exact this hA
                  · simp only [hA, if_false]
                    intro h
                    have := Finset.mem_insert_self i A
                    rw [h] at this
                    exact hA this
                · intro A _; exact Finset.mem_univ _
                · intro A _
                  by_cases hA : i ∈ A
                  · simp [hA, Finset.insert_erase hA]
                  · simp [hA, Finset.erase_insert hA]
              have hm0 : ∀ (X : Finset (D₁ ⊕ D₂)) (Z : Finset S),
                  0 ≤ maxVWMatch E (Sum.elim (fun _ => 0) c) w X Z := by
                intro X Z
                have hemp : (∅ : Finset ((D₁ ⊕ D₂) × S)) ∈ matchings E X Z := by
                  simp [matchings, isMatching_empty]
                refine le_trans (le_of_eq ?_) (Finset.le_sup' (vwWeight (Sum.elim (fun _ => 0) c) w) hemp)
                simp [vwWeight]
              have hmono : ∀ (X X' : Finset (D₁ ⊕ D₂)) (Z : Finset S), X ⊆ X' →
                  maxVWMatch E (Sum.elim (fun _ => 0) c) w X Z ≤
                    maxVWMatch E (Sum.elim (fun _ => 0) c) w X' Z := by
                intro X X' Z h
                unfold maxVWMatch
                apply Finset.sup'_le
                intro M hM
                apply Finset.le_sup' (f := vwWeight (Sum.elim (fun _ => 0) c) w)
                simp only [matchings, Finset.mem_filter, Finset.mem_univ, true_and] at hM ⊢
                exact ⟨fun e he => ⟨(hM.1 e he).1, h (hM.1 e he).2.1, (hM.1 e he).2.2⟩, hM.2.1, hM.2.2⟩
              have hadd : ∀ (B : Finset D₂) (Z : Finset S) (i : D₂) (j : S), i ∉ B → j ∈ Z →
                  E (Sum.inr i) j →
                  c i + w j + maxVWMatch E (Sum.elim (fun _ => 0) c) w (secondStage B) (Z.erase j) ≤
                    maxVWMatch E (Sum.elim (fun _ => 0) c) w (secondStage (insert i B)) Z := by
                intro B Z i j hi hj hE
                obtain ⟨M, hM, hMeq⟩ := Finset.exists_mem_eq_sup'
                  (matchings_nonempty E (secondStage B) (Z.erase j)) (vwWeight (Sum.elim (fun _ => 0) c) w)
                have hMm : IsMatching E (secondStage B) (Z.erase j) M := by
                  simpa [matchings] using hM
                have hnot : ((Sum.inr i : D₁ ⊕ D₂), j) ∉ M := fun h => by
                  have := (hMm.1 _ h).2.2; simp at this
                have hM' : insert ((Sum.inr i : D₁ ⊕ D₂), j) M ∈
                    matchings E (secondStage (insert i B)) Z := by
                  simp only [matchings, Finset.mem_filter, Finset.mem_univ, true_and]
                  refine ⟨?_, ?_, ?_⟩
                  · intro e he
                    rcases Finset.mem_insert.mp he with rfl | he
                    · exact ⟨hE, by simp [secondStage], hj⟩
                    · obtain ⟨h1, h2, h3⟩ := hMm.1 e he
                      refine ⟨h1, ?_, Finset.mem_of_mem_erase h3⟩
                      simp only [secondStage, Finset.mem_image] at h2 ⊢
                      obtain ⟨k, hk, hke⟩ := h2
                      exact ⟨k, Finset.mem_insert_of_mem hk, hke⟩
                  · intro e he e' he' hee
                    rcases Finset.mem_insert.mp he with rfl | he <;>
                      rcases Finset.mem_insert.mp he' with rfl | he'
                    · rfl
                    · exfalso
                      obtain ⟨_, h2, _⟩ := hMm.1 _ he'
                      simp only [secondStage, Finset.mem_image] at h2
                      obtain ⟨k, hk, hke⟩ := h2
                      rw [← hee] at hke
                      simp only [Sum.inr.injEq] at hke
                      exact hi (hke ▸ hk)
                    · exfalso
                      obtain ⟨_, h2, _⟩ := hMm.1 _ he
                      simp only [secondStage, Finset.mem_image] at h2
                      obtain ⟨k, hk, hke⟩ := h2
                      rw [hee] at hke
                      simp only [Sum.inr.injEq] at hke
                      exact hi (hke ▸ hk)
                    · exact hMm.2.1 e he e' he' hee
                  · intro e he e' he' hee
                    rcases Finset.mem_insert.mp he with rfl | he <;>
                      rcases Finset.mem_insert.mp he' with rfl | he'
                    · rfl
                    · exfalso
                      have h3 := (hMm.1 _ he').2.2
                      rw [← hee] at h3
                      simp at h3
                    · exfalso
                      have h3 := (hMm.1 _ he).2.2
                      rw [hee] at h3
                      simp at h3
                    · exact hMm.2.2 e he e' he' hee
                have h1 : maxVWMatch E (Sum.elim (fun _ => 0) c) w (secondStage B) (Z.erase j) =
                    vwWeight (Sum.elim (fun _ => 0) c) w M := hMeq
                have h2 : vwWeight (Sum.elim (fun _ => 0) c) w (insert ((Sum.inr i : D₁ ⊕ D₂), j) M) =
                    c i + w j + vwWeight (Sum.elim (fun _ => 0) c) w M := by
                  simp only [vwWeight, Finset.sum_insert hnot, Sum.elim_inr]
                rw [h1, ← h2]
                exact Finset.le_sup' (vwWeight (Sum.elim (fun _ => 0) c) w) hM'
              have key : ∀ T : Finset D₂, ∀ φ : S → ℝ, (∀ j, 0 ≤ φ j) →
                  (∀ j, φ j + ∑ k ∈ T, x (Sum.inr k) j ≤ 1) → ∀ Z : Finset S,
                  ∑ j ∈ Z, ∑ k ∈ T, (c k + w j) * x (Sum.inr k) j / (2 - φ j) ≤
                    ∑ A : Finset D₂, P A *
                      maxVWMatch E (Sum.elim (fun _ => 0) c) w (secondStage (A ∩ T)) Z := by
                intro T
                induction T using Finset.induction_on with
                | empty =>
                  intro φ _ _ Z
                  simp only [Finset.sum_empty, Finset.sum_const_zero]
                  exact Finset.sum_nonneg fun A _ => mul_nonneg (hP0 A) (hm0 _ _)
                | insert i T hiT ih =>
                  intro φ hφ0' hφ1' Z
                  obtain ⟨φ', hφ'⟩ : ∃ φ' : S → ℝ, ∀ j, φ' j = φ j + x (Sum.inr i) j := ⟨_, fun _ => rfl⟩
                  have hTsum : ∀ j, 0 ≤ ∑ k ∈ T, x (Sum.inr k) j :=
                    fun j => Finset.sum_nonneg fun k _ => hx0 _ j
                  have hφle : ∀ j, φ j + x (Sum.inr i) j + ∑ k ∈ T, x (Sum.inr k) j ≤ 1 := by
                    intro j; have := hφ1' j; rw [Finset.sum_insert hiT] at this; linarith
                  have hφ'0 : ∀ j, 0 ≤ φ' j := fun j => by rw [hφ']; linarith [hφ0' j, hx0 (Sum.inr i) j]
                  have hφ'1 : ∀ j, φ' j + ∑ k ∈ T, x (Sum.inr k) j ≤ 1 := fun j => by
                    rw [hφ']; exact hφle j
                  have IH := ih φ' hφ'0 hφ'1
                  have hd1 : ∀ j, 1 ≤ 2 - φ j := fun j => by
                    linarith [hφle j, hx0 (Sum.inr i) j, hTsum j]
                  have hd2 : ∀ j, 1 ≤ 2 - φ' j := fun j => by
                    rw [hφ']; linarith [hφle j, hTsum j]
                  obtain ⟨r, hr⟩ : ∃ r : S → ℝ, ∀ j, r j = x (Sum.inr i) j / (2 - φ j) := ⟨_, fun _ => rfl⟩
                  have hr0 : ∀ j, 0 ≤ r j := fun j => by
                    rw [hr]; exact div_nonneg (hx0 _ _) (by linarith [hd1 j])
                  have hrx : ∀ j, r j ≤ x (Sum.inr i) j := fun j => by
                    rw [hr]; exact div_le_self (hx0 _ _) (hd1 j)
                  have hrsum : ∑ j ∈ Z, r j ≤ π i :=
                    (Finset.sum_le_sum fun j _ => hrx j).trans
                      ((Finset.sum_le_univ_sum_of_nonneg (fun j => hx0 (Sum.inr i) j)).trans (hπ i))
                  have hrz : π i = 0 → ∀ j, r j = 0 := by
                    intro h0 j
                    have hs : ∑ j, x (Sum.inr i) j = 0 :=
                      le_antisymm (h0 ▸ hπ i) (Finset.sum_nonneg fun j _ => hx0 _ j)
                    have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hx0 (Sum.inr i) j)).mp hs j
                      (Finset.mem_univ j)
                    rw [hr, this, zero_div]
                  obtain ⟨q, hqd⟩ : ∃ q : S → ℝ, ∀ j, q j = r j / π i := ⟨_, fun _ => rfl⟩
                  have hq : ∀ j, π i * q j = r j := by
                    intro j
                    by_cases hπi : π i = 0
                    · rw [hπi, zero_mul, hrz hπi]
                    · rw [hqd]; field_simp
                  have hq0 : ∀ j, 0 ≤ q j := fun j => by rw [hqd]; exact div_nonneg (hr0 j) (hπ0 i)
                  have hqsum : ∑ j ∈ Z, q j ≤ 1 := by
                    simp only [hqd]
                    rw [← Finset.sum_div]
                    by_cases hπi : π i = 0
                    · rw [hπi, div_zero]; exact zero_le_one
                    · exact div_le_one_of_le₀ hrsum (hπ0 i)
                  have hqedge : ∀ j, q j ≠ 0 → E (Sum.inr i) j := by
                    intro j hqj
                    apply hxE
                    intro hx
                    apply hqj
                    rw [hqd, hr, hx, zero_div, zero_div]
                  obtain ⟨m, hm⟩ : ∃ m : Finset D₂ → Finset S → ℝ, ∀ A Z',
                      m A Z' = maxVWMatch E (Sum.elim (fun _ => 0) c) w (secondStage (A ∩ T)) Z' :=
                    ⟨_, fun _ _ => rfl⟩
                  obtain ⟨G, hG⟩ : ∃ G : Finset S → ℝ, ∀ Z', G Z' = ∑ A : Finset D₂, P A * m A Z' :=
                    ⟨_, fun _ => rfl⟩
                  obtain ⟨H, hH⟩ : ∃ H : S → ℝ, ∀ j,
                      H j = ∑ k ∈ T, (c k + w j) * x (Sum.inr k) j / (2 - φ' j) := ⟨_, fun _ => rfl⟩
                  have IH' : ∀ Z', ∑ j ∈ Z', H j ≤ G Z' := by
                    intro Z'
                    have := IH Z'
                    simp only [← hH, ← hm, ← hG] at this
                    exact this
                  obtain ⟨f, hf⟩ : ∃ f : Finset D₂ → ℝ, ∀ A,
                      f A = ∑ j ∈ Z, q j * (c i + w j + m A (Z.erase j)) - (∑ j ∈ Z, q j) * m A Z :=
                    ⟨_, fun _ => rfl⟩
                  have hmA : ∀ A Z', m (insert i A) Z' = m (A.erase i) Z' := by
                    intro A Z'
                    rw [hm, hm]
                    congr 2
                    ext k
                    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
                    by_cases hk : k = i
                    · subst hk; simp [hiT]
                    · simp [hk]
                  have hfind : ∀ A, f (insert i A) = f (A.erase i) := by
                    intro A; rw [hf, hf]; simp only [hmA]
                  have PW : ∀ A, m A Z + (if i ∈ A then f A else 0) ≤
                      maxVWMatch E (Sum.elim (fun _ => 0) c) w (secondStage (A ∩ insert i T)) Z := by
                    intro A
                    have hmono' : m A Z ≤
                        maxVWMatch E (Sum.elim (fun _ => 0) c) w (secondStage (A ∩ insert i T)) Z := by
                      rw [hm]
                      apply hmono
                      apply Finset.image_subset_image
                      intro k hk
                      simp only [Finset.mem_inter, Finset.mem_insert] at hk ⊢
                      exact ⟨hk.1, Or.inr hk.2⟩
                    by_cases hA : i ∈ A
                    · simp only [hA, if_true]
                      rw [hf]
                      have hins : A ∩ insert i T = insert i (A ∩ T) := Finset.inter_insert_of_mem hA
                      have hiAT : i ∉ A ∩ T := fun h => hiT (Finset.mem_inter.mp h).2
                      set m' := maxVWMatch E (Sum.elim (fun _ => 0) c) w (secondStage (A ∩ insert i T)) Z
                        with hm'
                      have h1 : ∑ j ∈ Z, q j * (c i + w j + m A (Z.erase j)) ≤ ∑ j ∈ Z, q j * m' := by
                        apply Finset.sum_le_sum
                        intro j hj
                        by_cases hqj : q j = 0
                        · rw [hqj, zero_mul, zero_mul]
                        · apply mul_le_mul_of_nonneg_left _ (hq0 j)
                          rw [hm, hm', hins]
                          exact hadd (A ∩ T) Z i j hiAT hj (hqedge j hqj)
                      have h2 : (1 - ∑ j ∈ Z, q j) * m A Z ≤ (1 - ∑ j ∈ Z, q j) * m' :=
                        mul_le_mul_of_nonneg_left hmono' (by linarith)
                      have h3 : ∑ j ∈ Z, q j * m' = (∑ j ∈ Z, q j) * m' := (Finset.sum_mul _ _ _).symm
                      nlinarith [h1, h2, h3]
                    · simp only [hA, if_false, add_zero]
                      exact hmono'
                  have S1 : ∑ A : Finset D₂, P A * (m A Z + (if i ∈ A then f A else 0)) ≤
                      ∑ A : Finset D₂, P A *
                        maxVWMatch E (Sum.elim (fun _ => 0) c) w (secondStage (A ∩ insert i T)) Z :=
                    Finset.sum_le_sum fun A _ => mul_le_mul_of_nonneg_left (PW A) (hP0 A)
                  have S2 : ∑ A : Finset D₂, P A * (m A Z + (if i ∈ A then f A else 0)) =
                      G Z + ∑ A : Finset D₂, P A * (if i ∈ A then f A else 0) := by
                    rw [hG, ← Finset.sum_add_distrib]
                    apply Finset.sum_congr rfl; intro A _; ring
                  have S3 := hind i f hfind
                  have S4 : ∑ A : Finset D₂, P A * f A = ∑ j ∈ Z, q j * (c i + w j) +
                      ∑ j ∈ Z, q j * G (Z.erase j) - (∑ j ∈ Z, q j) * G Z := by
                    simp only [hf, mul_sub, Finset.sum_sub_distrib]
                    congr 1
                    · rw [show ∑ A : Finset D₂, P A * ∑ j ∈ Z, q j * (c i + w j + m A (Z.erase j)) =
                          ∑ A : Finset D₂, ∑ j ∈ Z, (q j * (c i + w j) * P A + q j * (P A * m A (Z.erase j)))
                          from Finset.sum_congr rfl fun A _ => by
                            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring]
                      rw [Finset.sum_comm, ← Finset.sum_add_distrib]
                      apply Finset.sum_congr rfl
                      intro j _
                      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hPsum, ← Finset.mul_sum, hG]
                      ring
                    · rw [hG, Finset.mul_sum]
                      apply Finset.sum_congr rfl; intro A _; ring
                  have S5a : π i * ∑ j ∈ Z, q j * (c i + w j) = ∑ j ∈ Z, r j * (c i + w j) := by
                    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; rw [← hq j]; ring
                  have S5b : π i * ∑ j ∈ Z, q j * G (Z.erase j) = ∑ j ∈ Z, r j * G (Z.erase j) := by
                    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; rw [← hq j]; ring
                  have S5c : π i * ((∑ j ∈ Z, q j) * G Z) = (∑ j ∈ Z, r j) * G Z := by
                    rw [← mul_assoc, Finset.mul_sum]
                    congr 1
                    exact Finset.sum_congr rfl fun j _ => hq j
                  have S6 : (∑ j ∈ Z, r j) * (∑ j ∈ Z, H j) - ∑ j ∈ Z, r j * H j ≤
                      ∑ j ∈ Z, r j * G (Z.erase j) := by
                    have : (∑ j ∈ Z, r j) * (∑ j ∈ Z, H j) - ∑ j ∈ Z, r j * H j =
                        ∑ j ∈ Z, r j * ((∑ j' ∈ Z, H j') - H j) := by
                      simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
                    rw [this]
                    apply Finset.sum_le_sum
                    intro j hj
                    apply mul_le_mul_of_nonneg_left _ (hr0 j)
                    rw [← Finset.sum_erase_eq_sub hj]
                    exact IH' (Z.erase j)
                  have h1r : 0 ≤ 1 - ∑ j ∈ Z, r j := by linarith [hπ1 i]
                  have S7 : (∑ j ∈ Z, H j) - (∑ j ∈ Z, r j) * (∑ j ∈ Z, H j) ≤
                      G Z - (∑ j ∈ Z, r j) * G Z := by
                    nlinarith [IH' Z, h1r]
                  have LHSeq : ∑ j ∈ Z, ∑ k ∈ insert i T, (c k + w j) * x (Sum.inr k) j / (2 - φ j) =
                      ∑ j ∈ Z, r j * (c i + w j) + ∑ j ∈ Z, H j - ∑ j ∈ Z, r j * H j := by
                    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
                    apply Finset.sum_congr rfl
                    intro j _
                    rw [Finset.sum_insert hiT, hH, Finset.mul_sum, add_sub_assoc, ← Finset.sum_sub_distrib]
                    have e1 : 2 - φ j ≠ 0 := by linarith [hd1 j]
                    have e2 : 2 - (φ j + x (Sum.inr i) j) ≠ 0 := by have := hd2 j; rw [hφ'] at this; linarith
                    congr 1
                    · rw [hr]; ring
                    · apply Finset.sum_congr rfl
                      intro k _
                      rw [hr, hφ']
                      field_simp
                      ring
                  have S45 : π i * ∑ A : Finset D₂, P A * f A = ∑ j ∈ Z, r j * (c i + w j) +
                      ∑ j ∈ Z, r j * G (Z.erase j) - (∑ j ∈ Z, r j) * G Z := by
                    rw [S4, mul_sub, mul_add, S5a, S5b, S5c]
                  rw [LHSeq]
                  linarith [S1, S2, S3, S45, S6, S7]
              have := key Finset.univ φ hφ0 hφ1 Y
              simp only [Finset.inter_univ] at this
              exact this
            have L4 : ∀ (I : MPInstance D₁ D₂ S) (hI : ∀ i, Integrable (fun v : ℝ => v) (I.F i : Measure ℝ))
                (p : D₂ → ℝ) (N : Finset D₂ → Finset ((D₁ ⊕ D₂) × S))
                (hN1 : ∀ A, ∀ e ∈ N A, e.1 ∈ secondStage A)
                (hN2 : ∀ A, ∀ e ∈ N A, ∀ e' ∈ N A, e.2 = e'.2 → e = e'),
                Integrable (fun v => ∑ e ∈ N (acceptSet p v), Sum.elim (fun _ => 0) v e.1 +
                    weight I.w (N (acceptSet p v))) (valueLaw I) ∧
                ∫ v, (∑ e ∈ N (acceptSet p v), Sum.elim (fun _ => 0) v e.1 +
                    weight I.w (N (acceptSet p v))) ∂(valueLaw I) =
                  ∑ A : Finset D₂, (∏ k, if k ∈ A then ((I.F k : Measure ℝ) (Set.Ici (p k))).toReal
                      else 1 - ((I.F k : Measure ℝ) (Set.Ici (p k))).toReal) *
                    vwWeight (secondStageWeight I p) I.w (N A) := by
              intro I hI p N hN1 hN2
              classical
              have hP : IsProbabilityMeasure (valueLaw I) := by unfold valueLaw; infer_instance
              set π : D₂ → ℝ := fun k => ((I.F k : Measure ℝ) (Set.Ici (p k))).toReal with hπ
              let g : Finset D₂ → D₂ → ℝ → ℝ := fun A k t =>
                if k ∈ A then (if p k ≤ t then 1 else 0) else (if p k ≤ t then 0 else 1)
              let ind : Finset D₂ → (D₂ → ℝ) → ℝ := fun A v => ∏ k, g A k (v k)
              have hg0 : ∀ A k t, 0 ≤ g A k t := by
                intro A k t; simp only [g]; split_ifs <;> norm_num
              have hg1 : ∀ A k t, g A k t ≤ 1 := by
                intro A k t; simp only [g]; split_ifs <;> norm_num
              have hgm : ∀ A k, Measurable (g A k) := by
                intro A k
                simp only [g]
                split_ifs
                · exact Measurable.ite (measurableSet_Ici : MeasurableSet (Set.Ici (p k))) measurable_const
                    measurable_const
                · exact Measurable.ite (measurableSet_Ici : MeasurableSet (Set.Ici (p k))) measurable_const
                    measurable_const
              have hindm : ∀ A, Measurable (ind A) := by
                intro A
                exact Finset.measurable_prod _ fun k _ => (hgm A k).comp (measurable_pi_apply k)
              have hind0 : ∀ A v, 0 ≤ ind A v := fun A v => Finset.prod_nonneg fun k _ => hg0 A k _
              have hind1 : ∀ A v, ind A v ≤ 1 := fun A v =>
                Finset.prod_le_one (fun k _ => hg0 A k _) (fun k _ => hg1 A k _)
              have hind : ∀ A v, ind A v = if acceptSet p v = A then 1 else 0 := by
                intro A v
                split_ifs with h
                · apply Finset.prod_eq_one
                  intro k _
                  have hk : k ∈ A ↔ p k ≤ v k := by
                    rw [← h]; simp [acceptSet]
                  simp only [g]
                  by_cases hkA : k ∈ A
                  · rw [if_pos hkA, if_pos (hk.mp hkA)]
                  · rw [if_neg hkA, if_neg (fun h' => hkA (hk.mpr h'))]
                · obtain ⟨k, hk⟩ : ∃ k, ¬ (k ∈ A ↔ p k ≤ v k) := by
                    by_contra hc
                    push_neg at hc
                    apply h
                    ext k
                    simp only [acceptSet, Finset.mem_filter, Finset.mem_univ, true_and]
                    exact (hc k).symm
                  apply Finset.prod_eq_zero (Finset.mem_univ k)
                  simp only [g]
                  by_cases hkA : k ∈ A
                  · have : ¬ p k ≤ v k := fun h' => hk ⟨fun _ => h', fun _ => hkA⟩
                    rw [if_pos hkA, if_neg this]
                  · have : p k ≤ v k := by
                      by_contra h'; exact hk ⟨fun h'' => absurd h'' hkA, fun h'' => absurd h'' h'⟩
                    rw [if_neg hkA, if_pos this]
              -- integral of the coordinate factors
              have hFk : ∀ k, IsProbabilityMeasure (I.F k : Measure ℝ) := fun k => inferInstance
              have hgint : ∀ A k, ∫ t, g A k t ∂(I.F k : Measure ℝ) = if k ∈ A then π k else 1 - π k := by
                intro A k
                by_cases hkA : k ∈ A
                · have : g A k = (Set.Ici (p k)).indicator 1 := by
                    ext t; simp [g, hkA, Set.indicator, Set.mem_Ici]
                  rw [this, integral_indicator_one measurableSet_Ici, if_pos hkA, measureReal_def]
                · have : g A k = (Set.Ici (p k))ᶜ.indicator 1 := by
                    ext t; by_cases ht : p k ≤ t <;> simp [g, hkA, Set.indicator, ht]
                  rw [this, integral_indicator_one measurableSet_Ici.compl, if_neg hkA,
                    measureReal_compl measurableSet_Ici, probReal_univ, measureReal_def]
              have hI1 : ∀ A, ∫ v, ind A v ∂(valueLaw I) = ∏ k, (if k ∈ A then π k else 1 - π k) := by
                intro A
                simp only [ind, valueLaw]
                rw [integral_fintype_prod_eq_prod (fun k => g A k)]
                exact Finset.prod_congr rfl fun k _ => hgint A k
              have hcm : ∀ k, ∫ t, (if p k ≤ t then (1:ℝ) else 0) * t ∂(I.F k : Measure ℝ) =
                  π k * condMean (I.F k) (p k) := by
                intro k
                have : (fun t : ℝ => (if p k ≤ t then (1:ℝ) else 0) * t) = (Set.Ici (p k)).indicator id := by
                  ext t; simp [Set.indicator, Set.mem_Ici]
                rw [this, integral_indicator measurableSet_Ici]
                simp only [condMean, id]
                by_cases h0 : π k = 0
                · rw [h0, zero_mul]
                  have : ((I.F k : Measure ℝ) (Set.Ici (p k))) = 0 := by
                    rcases (ENNReal.toReal_eq_zero_iff _).mp h0 with h | h
                    · exact h
                    · exact absurd h (measure_ne_top _ _)
                  rw [Measure.restrict_eq_zero.mpr this, integral_zero_measure]
                · have h0' : ((I.F k : Measure ℝ) (Set.Ici (p k))).toReal ≠ 0 := h0
                  change _ = ((I.F k : Measure ℝ) (Set.Ici (p k))).toReal * _
                  rw [mul_div_cancel₀ _ h0']
              have hI2 : ∀ A, ∀ k ∈ A, ∫ v, ind A v * v k ∂(valueLaw I) =
                  (∏ k, (if k ∈ A then π k else 1 - π k)) * condMean (I.F k) (p k) := by
                intro A k hkA
                have hrw : (fun v : D₂ → ℝ => ind A v * v k) =
                    fun v => ∏ k', (g A k' (v k') * (if k' = k then v k' else 1)) := by
                  ext v
                  rw [Finset.prod_mul_distrib, Finset.prod_ite_eq']
                  simp [ind]
                rw [hrw]
                simp only [valueLaw]
                rw [integral_fintype_prod_eq_prod (fun k' t => g A k' t * (if k' = k then t else 1))]
                have : ∀ k', ∫ t, g A k' t * (if k' = k then t else 1) ∂(I.F k' : Measure ℝ) =
                    (if k' ∈ A then π k' else 1 - π k') * (if k' = k then condMean (I.F k) (p k) else 1) := by
                  intro k'
                  by_cases hk : k' = k
                  · subst hk
                    simp only [if_true, if_pos hkA]
                    rw [← hcm]
                    congr 1; ext t; simp [g, hkA]
                  · simp only [if_neg hk, mul_one]
                    exact hgint A k'
                rw [Finset.prod_congr rfl fun k' _ => this k', Finset.prod_mul_distrib, Finset.prod_ite_eq']
                simp
              -- integrability
              have hindI : ∀ A, Integrable (ind A) (valueLaw I) := by
                intro A
                refine Integrable.of_bound (hindm A).aestronglyMeasurable 1 (Filter.Eventually.of_forall ?_)
                intro v
                rw [Real.norm_eq_abs, abs_of_nonneg (hind0 A v)]
                exact hind1 A v
              have hcoordI : ∀ k, Integrable (fun v : D₂ → ℝ => v k) (valueLaw I) := by
                intro k
                have h := (measurePreserving_eval (fun i => (I.F i : Measure ℝ)) k).integrable_comp
                  (g := fun t : ℝ => t) (hI k).aestronglyMeasurable
                exact h.mpr (hI k)
              have hind2I : ∀ A (d : D₁ ⊕ D₂), Integrable (fun v => ind A v * Sum.elim (fun _ => 0) v d)
                  (valueLaw I) := by
                intro A d
                rcases d with d | k
                · simp
                · simp only [Sum.elim_inr]
                  refine Integrable.mono' (hcoordI k).abs
                    ((hindm A).mul (measurable_pi_apply k)).aestronglyMeasurable
                    (Filter.Eventually.of_forall fun v => ?_)
                  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hind0 A v)]
                  exact mul_le_of_le_one_left (abs_nonneg _) (hind1 A v)
              have hpt : ∀ v, (∑ e ∈ N (acceptSet p v), Sum.elim (fun _ => 0) v e.1 +
                    weight I.w (N (acceptSet p v))) =
                  ∑ A : Finset D₂, (∑ e ∈ N A, ind A v * Sum.elim (fun _ => 0) v e.1 +
                    ind A v * weight I.w (N A)) := by
                intro v
                simp only [hind, ite_mul, one_mul, zero_mul]
                simp [Finset.sum_add_distrib, Finset.sum_ite_eq]
              have hfun : (fun v => ∑ e ∈ N (acceptSet p v), Sum.elim (fun _ => 0) v e.1 +
                    weight I.w (N (acceptSet p v))) =
                  fun v => ∑ A : Finset D₂, (∑ e ∈ N A, ind A v * Sum.elim (fun _ => 0) v e.1 +
                    ind A v * weight I.w (N A)) := funext hpt
              have hInt : ∀ A, Integrable (fun v => ∑ e ∈ N A, ind A v * Sum.elim (fun _ => 0) v e.1 +
                    ind A v * weight I.w (N A)) (valueLaw I) := by
                intro A
                exact (integrable_finsetSum _ fun e _ => hind2I A e.1).add ((hindI A).mul_const _)
              refine ⟨?_, ?_⟩
              · rw [hfun]; exact integrable_finsetSum _ fun A _ => hInt A
              · rw [hfun, integral_finsetSum _ fun A _ => hInt A]
                refine Finset.sum_congr rfl fun A _ => ?_
                rw [integral_add (integrable_finsetSum _ fun e _ => hind2I A e.1) ((hindI A).mul_const _),
                  integral_finsetSum _ fun e _ => hind2I A e.1, integral_mul_const, hI1]
                have hw : weight I.w (N A) = ∑ e ∈ N A, I.w e.2 := by
                  unfold weight matchedSupply
                  rw [Finset.sum_image]
                  intro e he e' he' h
                  exact hN2 A e he e' he' h
                have hterm : ∀ e ∈ N A, ∫ v, ind A v * Sum.elim (fun _ => 0) v e.1 ∂(valueLaw I) =
                    (∏ k, (if k ∈ A then π k else 1 - π k)) * secondStageWeight I p e.1 := by
                  intro e he
                  have h1 := hN1 A e he
                  simp only [secondStage, Finset.mem_image] at h1
                  obtain ⟨k, hk, hke⟩ := h1
                  rw [← hke]
                  simp only [Sum.elim_inr, secondStageWeight]
                  exact hI2 A k hk
                rw [Finset.sum_congr rfl hterm, hw, vwWeight, ← Finset.mul_sum, Finset.sum_add_distrib]
                ring
            have L5 : ∀ (I : MPInstance D₁ D₂ S) (hI : I.Regular),
                ∃ x, IsFracMatching I.E Finset.univ Finset.univ x ∧ optOfflineMP I ≤ earObjective I x := by
              intro I hI
              classical
              set μ := valueLaw I with hμ
              have hμP : IsProbabilityMeasure μ := by rw [hμ]; unfold valueLaw; infer_instance
              set Ms := matchings I.E Finset.univ Finset.univ with hMs
              let f : (D₂ → ℝ) → Finset ((D₁ ⊕ D₂) × S) → ℝ := fun v M => vwWeight (offlineWeight I v) I.w M
              have hfmeas : ∀ M, Measurable fun v => f v M := by
                intro M
                apply Finset.measurable_sum
                intro e _
                rcases e with ⟨d | d, j⟩
                · exact (show Measurable fun _ : D₂ → ℝ => I.ŵ₁ d + I.w j from measurable_const)
                · exact (show Measurable fun a : D₂ → ℝ => a d + I.w j from
                    (measurable_pi_apply d).add measurable_const)
              let idx : Finset ((D₁ ⊕ D₂) × S) → ℕ := fun M => (Fintype.equivFin _ M : ℕ)
              have hidx : Function.Injective idx := Fin.val_injective.comp (Equiv.injective _)
              let P : (D₂ → ℝ) → Finset ((D₁ ⊕ D₂) × S) → Prop := fun v M =>
                M ∈ Ms ∧ ∀ M' ∈ Ms, f v M' ≤ f v M ∧ (f v M' = f v M → idx M ≤ idx M')
              have hPex : ∀ v, ∃ M, P v M := by
                intro v
                obtain ⟨M0, hM0, hM0eq⟩ :=
                  Finset.exists_mem_eq_sup' (matchings_nonempty I.E Finset.univ Finset.univ) (f v)
                have hne : (Ms.filter fun M => f v M = f v M0).Nonempty := ⟨M0, by simp only [Finset.mem_filter]; exact ⟨hM0, trivial⟩⟩
                obtain ⟨M1, hM1, hmin⟩ := Finset.exists_min_image _ idx hne
                simp only [Finset.mem_filter] at hM1
                refine ⟨M1, hM1.1, fun M' hM' => ⟨?_, fun heq => hmin M' (by simp [hM', heq, hM1.2])⟩⟩
                rw [hM1.2, ← hM0eq]; exact Finset.le_sup' (f v) hM'
              have hPuniq : ∀ v M M', P v M → P v M' → M = M' := by
                intro v M M' h h'
                have e1 := (h.2 M' h'.1).1
                have e2 := (h'.2 M h.1).1
                have i1 := (h.2 M' h'.1).2 (le_antisymm e1 e2)
                have i2 := (h'.2 M h.1).2 (le_antisymm e2 e1)
                exact hidx (le_antisymm i1 i2)
              let sel : (D₂ → ℝ) → Finset ((D₁ ⊕ D₂) × S) := fun v => Classical.choose (hPex v)
              have hsel : ∀ v, P v (sel v) := fun v => Classical.choose_spec (hPex v)
              have hselset : ∀ M, {v | sel v = M} = {v | P v M} := by
                intro M; ext v; simp only [Set.mem_ofPred_eq]
                exact ⟨fun h => h ▸ hsel v, fun h => hPuniq v _ _ (hsel v) h⟩
              have hPmeas : ∀ M, MeasurableSet {v | P v M} := by
                intro M
                by_cases hM : M ∈ Ms
                · have : {v | P v M} = ⋂ M' ∈ Ms,
                      ({v | f v M' ≤ f v M} ∩ {v | f v M' = f v M → idx M ≤ idx M'}) := by
                    ext v; simp [P, hM]
                  rw [this]
                  refine Finset.measurableSet_biInter _ fun M' _ => ?_
                  refine (measurableSet_le (hfmeas M') (hfmeas M)).inter ?_
                  by_cases hi : idx M ≤ idx M'
                  · simp [hi]
                  · have : {v | f v M' = f v M → idx M ≤ idx M'} = {v | f v M' = f v M}ᶜ := by
                      ext v; simp [hi]
                    rw [this]; exact (measurableSet_eq_fun (hfmeas M') (hfmeas M)).compl
                · have : {v | P v M} = ∅ := by ext v; simp [P, hM]
                  rw [this]; exact MeasurableSet.empty
              have hmemmeas : ∀ e, MeasurableSet {v | e ∈ sel v} := by
                intro e
                have : {v | e ∈ sel v} = ⋃ M ∈ (Finset.univ.filter fun M : Finset ((D₁ ⊕ D₂) × S) => e ∈ M),
                    {v | sel v = M} := by
                  ext v; simp
                rw [this]
                exact Finset.measurableSet_biUnion _ fun M _ => (hselset M) ▸ hPmeas M
              have hselM : ∀ v, IsMatching I.E Finset.univ Finset.univ (sel v) := by
                intro v
                have := (hsel v).1
                simp only [hMs, matchings, Finset.mem_filter] at this
                exact this.2
              let χ : (D₁ ⊕ D₂) × S → (D₂ → ℝ) → ℝ := fun e v => if e ∈ sel v then 1 else 0
              have hχmeas : ∀ e, Measurable (χ e) := fun e =>
                Measurable.ite (hmemmeas e) measurable_const measurable_const
              have hχ0 : ∀ e v, 0 ≤ χ e v := by intro e v; simp only [χ]; split_ifs <;> norm_num
              have hχ1 : ∀ e v, χ e v ≤ 1 := by intro e v; simp only [χ]; split_ifs <;> norm_num
              have hχb : ∀ e, ∀ᵐ v ∂μ, ‖χ e v‖ ≤ 1 := fun e => ae_of_all _ fun v => by
                rw [Real.norm_eq_abs, abs_of_nonneg (hχ0 e v)]; exact hχ1 e v
              have hχint : ∀ e, Integrable (χ e) μ := fun e =>
                Integrable.mono' (integrable_const (1:ℝ)) (hχmeas e).aestronglyMeasurable (hχb e)
              have hrow : ∀ d v, ∑ j, χ (d, j) v ≤ 1 := by
                intro d v
                simp only [χ]
                rw [Finset.sum_boole]
                have : (Finset.univ.filter fun j => (d, j) ∈ sel v).card ≤ 1 := by
                  rw [Finset.card_le_one]
                  intro a ha b hb
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
                  have := (hselM v).2.1 _ ha _ hb rfl
                  simpa using this
                exact_mod_cast this
              have hcol : ∀ j v, ∑ d, χ (d, j) v ≤ 1 := by
                intro j v
                simp only [χ]
                rw [Finset.sum_boole]
                have : (Finset.univ.filter fun d => (d, j) ∈ sel v).card ≤ 1 := by
                  rw [Finset.card_le_one]
                  intro a ha b hb
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
                  have := (hselM v).2.2 _ ha _ hb rfl
                  simpa using this
                exact_mod_cast this
              let x : D₁ ⊕ D₂ → S → ℝ := fun d j => ∫ v, χ (d, j) v ∂μ
              have hxsum_row : ∀ d, ∑ j, x d j = ∫ v, ∑ j, χ (d, j) v ∂μ := fun d =>
                (integral_finsetSum _ fun j _ => hχint _).symm
              have hxsum_col : ∀ j, ∑ d, x d j = ∫ v, ∑ d, χ (d, j) v ∂μ := fun j =>
                (integral_finsetSum _ fun d _ => hχint _).symm
              have hle1 : ∀ g : (D₂ → ℝ) → ℝ, (∀ v, g v ≤ 1) → ∫ v, g v ∂μ ≤ 1 := by
                intro g hg
                by_cases hgi : Integrable g μ
                · calc ∫ v, g v ∂μ ≤ ∫ v, (1:ℝ) ∂μ := integral_mono hgi (integrable_const _) hg
                    _ = 1 := by simp
                · rw [integral_undef hgi]; norm_num
              have hfrac : IsFracMatching I.E Finset.univ Finset.univ x := by
                refine ⟨fun d j => integral_nonneg (hχ0 _), ?_, ?_, ?_⟩
                · intro d j hx
                  refine ⟨?_, Finset.mem_univ _, Finset.mem_univ _⟩
                  by_contra hE
                  apply hx
                  have : ∀ v, χ (d, j) v = 0 := by
                    intro v
                    simp only [χ]
                    split_ifs with h
                    · exact absurd ((hselM v).1 _ h).1 hE
                    · rfl
                  simp only [x, this, integral_zero]
                · intro d; rw [hxsum_row]; exact hle1 _ (hrow d)
                · intro j; rw [hxsum_col]; exact hle1 _ (hcol j)
              have hbath : ∀ k (h : (D₂ → ℝ) → ℝ), Measurable h → (∀ v, 0 ≤ h v) → (∀ v, h v ≤ 1) →
                  ∫ v, v k * h v ∂μ ≤
                    condMean (I.F k) (threshold (I.F k) (∫ v, h v ∂μ)) * ∫ v, h v ∂μ := by
                intro k h hhm hh0 hh1
                have hmp : MeasurePreserving (Function.eval k) μ (I.F k : Measure ℝ) :=
                  measurePreserving_eval (μ := fun i => (I.F i : Measure ℝ)) k
                have hmarg : ∀ φ : ℝ → ℝ, Measurable φ → ∫ v, φ (v k) ∂μ = ∫ t, φ t ∂(I.F k : Measure ℝ) := by
                  intro φ hφ
                  conv_rhs => rw [← hmp.map_eq]
                  rw [integral_map hmp.measurable.aemeasurable hφ.aestronglyMeasurable]
                have hvk : Integrable (fun v : D₂ → ℝ => v k) μ :=
                  hmp.integrable_comp_of_integrable (hI k).2
                have hhint : Integrable h μ :=
                  Integrable.mono' (integrable_const (1:ℝ)) hhm.aestronglyMeasurable
                    (ae_of_all _ fun v => by rw [Real.norm_eq_abs, abs_of_nonneg (hh0 v)]; exact hh1 v)
                have hint : Integrable (fun v => v k * h v) μ :=
                  hvk.mul_bdd hhm.aestronglyMeasurable
                    (ae_of_all _ fun v => by rw [Real.norm_eq_abs, abs_of_nonneg (hh0 v)]; exact hh1 v)
                set y := ∫ v, h v ∂μ with hy
                have hy0 : 0 ≤ y := integral_nonneg hh0
                have hy1 : y ≤ 1 := hle1 h hh1
                rcases eq_or_lt_of_le hy0 with hyz | hypos
                · have hae : h =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg hh0 hhint).mp hyz.symm
                  rw [← hyz, mul_zero]
                  apply le_of_eq
                  apply integral_eq_zero_of_ae
                  filter_upwards [hae] with v hv
                  simp [hv]
                · haveI := (hI k).1
                  obtain ⟨hF, hT⟩ := L1 (I.F k : Measure ℝ) (I.F_nonneg k) y hypos hy1
                  set T := threshold (I.F k) y with hTdef
                  have hφ1m : Measurable ((Set.Ici T).indicator (fun t : ℝ => t)) :=
                    measurable_id.indicator measurableSet_Ici
                  have hφ2m : Measurable ((Set.Ici T).indicator (1 : ℝ → ℝ)) :=
                    measurable_const.indicator measurableSet_Ici
                  have hi1 : Integrable (fun v : D₂ → ℝ => (Set.Ici T).indicator (fun t : ℝ => t) (v k)) μ :=
                    hmp.integrable_comp_of_integrable ((hI k).2.indicator measurableSet_Ici)
                  have hi2 : Integrable (fun v : D₂ → ℝ => (Set.Ici T).indicator (1 : ℝ → ℝ) (v k)) μ :=
                    hmp.integrable_comp_of_integrable ((integrable_const (1:ℝ)).indicator measurableSet_Ici)
                  have e1 : ∫ v, (Set.Ici T).indicator (fun t : ℝ => t) (v k) ∂μ =
                      ∫ t in Set.Ici T, t ∂(I.F k : Measure ℝ) := by
                    rw [hmarg _ hφ1m, integral_indicator measurableSet_Ici]
                  have e2 : ∫ v, (Set.Ici T).indicator (1 : ℝ → ℝ) (v k) ∂μ = y := by
                    rw [hmarg _ hφ2m, integral_indicator_one measurableSet_Ici, measureReal_def, hF]
                  have hpt : ∀ v, v k * h v ≤ (Set.Ici T).indicator (fun t : ℝ => t) (v k) +
                      T * (h v - (Set.Ici T).indicator (1 : ℝ → ℝ) (v k)) := by
                    intro v
                    by_cases hTv : T ≤ v k
                    · simp only [Set.indicator, Set.mem_Ici, hTv, if_true, Pi.one_apply]
                      nlinarith [mul_nonneg (sub_nonneg.mpr hTv) (sub_nonneg.mpr (hh1 v))]
                    · simp only [Set.indicator, Set.mem_Ici, hTv, if_false]
                      push Not at hTv
                      nlinarith [mul_nonneg (sub_nonneg.mpr hTv.le) (hh0 v)]
                  have hmono : ∫ v, v k * h v ∂μ ≤ ∫ v, ((Set.Ici T).indicator (fun t : ℝ => t) (v k) +
                      T * (h v - (Set.Ici T).indicator (1 : ℝ → ℝ) (v k))) ∂μ :=
                    integral_mono hint (hi1.add ((hhint.sub hi2).const_mul T)) hpt
                  have hi3 : Integrable (fun v => T * (h v - (Set.Ici T).indicator (1 : ℝ → ℝ) (v k))) μ :=
                    (hhint.sub hi2).const_mul T
                  have hi4 : Integrable (fun v => h v - (Set.Ici T).indicator (1 : ℝ → ℝ) (v k)) μ :=
                    hhint.sub hi2
                  rw [integral_add hi1 hi3, integral_const_mul, integral_sub hhint hi2, e1, e2, sub_self,
                    mul_zero, add_zero] at hmono
                  refine hmono.trans (le_of_eq ?_)
                  rw [condMean, hF]
                  field_simp
              have hvkint : ∀ k, Integrable (fun v : D₂ → ℝ => v k) μ := fun k =>
                (measurePreserving_eval (μ := fun i => (I.F i : Measure ℝ)) k).integrable_comp_of_integrable
                  (hI k).2
              have hG : ∀ v, maxVWMatch I.E (offlineWeight I v) I.w Finset.univ Finset.univ =
                  ∑ e, (offlineWeight I v e.1 + I.w e.2) * χ e v := by
                intro v
                have hP := hsel v
                have h1 : maxVWMatch I.E (offlineWeight I v) I.w Finset.univ Finset.univ = f v (sel v) :=
                  le_antisymm (Finset.sup'_le _ _ fun M hM => (hP.2 M hM).1) (Finset.le_sup' (f v) hP.1)
                rw [h1]
                simp only [χ, mul_ite, mul_one, mul_zero]
                rw [Finset.sum_ite_mem, Finset.univ_inter]
                rfl
              have hterm : ∀ e, Integrable (fun v => (offlineWeight I v e.1 + I.w e.2) * χ e v) μ := by
                intro e
                rcases e with ⟨d | d, j⟩
                · exact (hχint (Sum.inl d, j)).const_mul (I.ŵ₁ d + I.w j)
                · exact ((hvkint d).add (integrable_const _)).mul_bdd (hχmeas _).aestronglyMeasurable (hχb _)
              have hQint : ∀ k j, Integrable (fun v : D₂ → ℝ => v k * χ (Sum.inr k, j) v) μ := fun k j =>
                (hvkint k).mul_bdd (hχmeas _).aestronglyMeasurable (hχb _)
              let Q : D₂ → S → ℝ := fun k j => ∫ v, v k * χ (Sum.inr k, j) v ∂μ
              have hopt : optOfflineMP I = ∑ i, ∑ j, (I.ŵ₁ i + I.w j) * x (Sum.inl i) j +
                  ∑ k, ∑ j, (Q k j + I.w j * x (Sum.inr k) j) := by
                have h0 : optOfflineMP I = ∫ v, ∑ e, (offlineWeight I v e.1 + I.w e.2) * χ e v ∂μ := by
                  unfold optOfflineMP; simp only [hG]; rfl
                rw [h0, integral_finsetSum _ fun e _ => hterm e, Fintype.sum_prod_type,
                  Fintype.sum_sum_type]
                congr 1
                · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
                  simp only [offlineWeight, Sum.elim_inl]
                  exact integral_const_mul _ _
                · refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
                  simp only [offlineWeight, Sum.elim_inr, add_mul]
                  rw [integral_add (hQint k j) ((hχint _).const_mul _), integral_const_mul]
              have hQ : ∀ k, ∑ j, Q k j ≤ condMean (I.F k) (threshold (I.F k)
                  (demandLoad x (Sum.inr k))) * demandLoad x (Sum.inr k) := by
                intro k
                have hsumQ : ∑ j, Q k j = ∫ v, v k * ∑ j, χ (Sum.inr k, j) v ∂μ := by
                  rw [← integral_finsetSum _ fun j _ => hQint k j]
                  congr 1; ext v; rw [Finset.mul_sum]
                have hdl : demandLoad x (Sum.inr k) = ∫ v, ∑ j, χ (Sum.inr k, j) v ∂μ := hxsum_row _
                rw [hsumQ, hdl]
                exact hbath k _ (Finset.measurable_sum _ fun j _ => hχmeas _)
                  (fun v => Finset.sum_nonneg fun j _ => hχ0 _ v) (hrow _)
              refine ⟨x, hfrac, ?_⟩
              rw [hopt]
              unfold earObjective
              have hA : ∑ j, I.w j * supplyLoad x j =
                  ∑ i, ∑ j, I.w j * x (Sum.inl i) j + ∑ k, ∑ j, I.w j * x (Sum.inr k) j := by
                unfold supplyLoad
                simp only [Fintype.sum_sum_type, mul_add, Finset.mul_sum, Finset.sum_add_distrib]
                congr 1 <;> exact Finset.sum_comm
              have hB : ∑ i, ∑ j, (I.ŵ₁ i + I.w j) * x (Sum.inl i) j =
                  ∑ i, I.ŵ₁ i * demandLoad x (Sum.inl i) + ∑ i, ∑ j, I.w j * x (Sum.inl i) j := by
                unfold demandLoad
                simp only [add_mul, Finset.sum_add_distrib, Finset.mul_sum]
              have hC : ∑ k, ∑ j, (Q k j + I.w j * x (Sum.inr k) j) =
                  ∑ k, ∑ j, Q k j + ∑ k, ∑ j, I.w j * x (Sum.inr k) j := by
                simp only [Finset.sum_add_distrib]
              have hD := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hQ k
              linarith
            -- assembly
            obtain ⟨xs, hxs, hopt⟩ := L5 I hreg
            have hEAR : optOfflineMP I ≤ earObjective I r.x := hopt.trans (r.x_opt.2 xs hxs)
            set x := r.x with hxdef
            obtain ⟨hx0, hxE', hrow, hcol⟩ := r.x_opt.1
            have hxE : ∀ d j, x d j ≠ 0 → I.E d j := fun d j h => (hxE' d j h).1
            have hP : IsProbabilityMeasure (valueLaw I) := by unfold valueLaw; infer_instance
            have hlist : ∀ f : D₁ → ℝ, (r.order.map f).sum = ∑ i, f i := by
              intro f
              rw [← List.sum_toFinset f r.order_nodup]
              congr 1
              ext i; simp [r.order_complete i]
            set c : D₂ → ℝ := fun k => condMean (I.F k) (r.p k) with hc
            set πk : D₂ → ℝ := fun k => ((I.F k : Measure ℝ) (Set.Ici (r.p k))).toReal with hπk
            set θf : S → ℝ := fun j => ∑ i : D₁, x (Sum.inl i) j with hθf
            set R : S → ℝ := fun j => ∑ k, (c k + I.w j) * x (Sum.inr k) j with hR
            set Φ : Finset ((D₁ ⊕ D₂) × S) → ℝ := fun M =>
              ∑ e ∈ M, Sum.elim I.ŵ₁ (fun _ => 0) e.1 + weight I.w M +
                ∑ j ∈ Finset.univ \ matchedSupply M, R j / (2 - (0 + θf j)) with hΦ
            have hload : ∀ j, θf j + ∑ k, x (Sum.inr k) j ≤ 1 := by
              intro j; have := hcol j; rw [Fintype.sum_sum_type] at this; exact this
            have hθf0 : ∀ j, 0 ≤ θf j := fun j => Finset.sum_nonneg fun i _ => hx0 _ _
            have hD2nn : ∀ j, 0 ≤ ∑ k, x (Sum.inr k) j := fun j => Finset.sum_nonneg fun i _ => hx0 _ _
            have hθf1 : ∀ j, θf j ≤ 1 := fun j => by linarith [hload j, hD2nn j]
            -- key price facts
            have hpk : ∀ k, 0 < demandLoad x (Sum.inr k) →
                πk k = demandLoad x (Sum.inr k) ∧ c k = condMean (I.F k)
                  (threshold (I.F k) (demandLoad x (Sum.inr k))) := by
              intro k hk
              have hp := r.p_eq k hk
              haveI := (hreg k).1
              have := L1 (I.F k) (I.F_nonneg k) (demandLoad x (Sum.inr k)) hk (hrow _)
              refine ⟨?_, ?_⟩
              · simp only [hπk, hp]; exact this.1
              · simp only [hc, hp]; rfl
            -- Step 1
            have step1 : ∀ M, Φ M ≤ ∫ v, marketEff I M (r.M₂ M) r.p v ∂(valueLaw I) := by
              intro M
              have hm := r.M₂_matching M
              obtain ⟨hint, heq⟩ := L4 I (fun i => (hreg i).2) r.p (r.M₂ M)
                (fun A e he => ((hm A).1 e he).2.1) (fun A e he e' he' h => (hm A).2.2 e he e' he' h)
              have hsplitw : ∀ A, weight I.w (M ∪ r.M₂ M A) = weight I.w M + weight I.w (r.M₂ M A) := by
                intro A
                unfold weight
                rw [matchedSupply, Finset.image_union]
                apply Finset.sum_union
                rw [Finset.disjoint_left]
                intro j hj1 hj2
                simp only [Finset.mem_image] at hj2
                obtain ⟨e, he, rfl⟩ := hj2
                have := ((hm A).1 e he).2.2
                simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at this
                exact this hj1
              have hme : (fun v => marketEff I M (r.M₂ M) r.p v) = fun v =>
                  (∑ e ∈ M, Sum.elim I.ŵ₁ (fun _ => 0) e.1 + weight I.w M) +
                  (∑ e ∈ r.M₂ M (acceptSet r.p v), Sum.elim (fun _ => 0) v e.1 +
                    weight I.w (r.M₂ M (acceptSet r.p v))) := by
                ext v; simp only [marketEff, hsplitw]; ring
              rw [hme, integral_add (integrable_const _) hint, integral_const, heq]
              simp only [probReal_univ, one_smul, hΦ]
              refine add_le_add le_rfl ?_
              have h3 := L3 I.E I.w c πk x θf hx0 hxE (fun k => by
                  by_cases hk : 0 < demandLoad x (Sum.inr k)
                  · rw [(hpk k hk).1]; rfl
                  · have : demandLoad x (Sum.inr k) ≤ 0 := not_lt.mp hk
                    exact this.trans ENNReal.toReal_nonneg)
                (fun k => by
                  simp only [hπk]
                  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one))
                hθf0 hload (Finset.univ \ matchedSupply M)
              have hlhs : ∑ j ∈ Finset.univ \ matchedSupply M, R j / (2 - (0 + θf j)) =
                  ∑ j ∈ Finset.univ \ matchedSupply M, ∑ k, (c k + I.w j) * x (Sum.inr k) j / (2 - θf j) := by
                refine Finset.sum_congr rfl fun j _ => ?_
                simp only [hR, zero_add, Finset.sum_div]
              rw [hlhs]
              refine h3.trans (Finset.sum_le_sum fun A _ => ?_)
              have hPA : 0 ≤ ∏ k, if k ∈ A then πk k else 1 - πk k := by
                refine Finset.prod_nonneg fun k _ => ?_
                have h1 : πk k ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
                have h0 : 0 ≤ πk k := ENNReal.toReal_nonneg
                split_ifs <;> linarith
              refine mul_le_mul_of_nonneg_left ?_ hPA
              exact Finset.sup'_le _ _ fun M' hM' => r.M₂_max M A M' (by
                simp only [matchings, Finset.mem_filter] at hM'; exact hM'.2)
            have hlaw0 : ∀ M, 0 ≤ firstStageLaw x r.order M := by
              intro M; unfold firstStageLaw
              exact L2b x hx0 (fun i => hrow _) r.order (fun _ => 0) _ (fun M => by split_ifs <;> norm_num)
                (fun j => by simp only [zero_add, hlist]; exact hθf1 j) M
            have hALG : ∑ M, firstStageLaw x r.order M * Φ M ≤ r.efficiency :=
              Finset.sum_le_sum fun M _ => mul_le_mul_of_nonneg_left (step1 M) (hlaw0 M)
            have hval : ∑ M, firstStageLaw x r.order M * Φ M =
                ∑ j, ((∑ i, (I.ŵ₁ i + I.w j) * x (Sum.inl i) j) + R j) / 2 := by
              unfold firstStageLaw
              have := L2 x I.ŵ₁ I.w R hx0 r.order (fun _ => 0)
                (open Classical in fun M => if M = ∅ then 1 else 0)
                (fun j => by simp only [zero_add, hlist]; linarith [hθf1 j])
              simp only [hlist] at this
              simp only [hΦ, hθf]
              rw [this]
              simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
              simp [matchedSupply, weight]
            have hk : ∀ k, condMean (I.F k) (threshold (I.F k) (demandLoad x (Sum.inr k))) *
                demandLoad x (Sum.inr k) = ∑ j, c k * x (Sum.inr k) j := by
              intro k
              by_cases hk : 0 < demandLoad x (Sum.inr k)
              · rw [← (hpk k hk).2]; simp [demandLoad, Finset.mul_sum]
              · have h0 : demandLoad x (Sum.inr k) = 0 :=
                  le_antisymm (not_lt.mp hk) (Finset.sum_nonneg fun j _ => hx0 _ _)
                have hz : ∀ j, x (Sum.inr k) j = 0 := fun j =>
                  (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hx0 _ _)).mp h0 j (Finset.mem_univ _)
                simp [h0, hz]
            have hEARv : earObjective I x = ∑ j, ((∑ i, (I.ŵ₁ i + I.w j) * x (Sum.inl i) j) + R j) := by
              unfold earObjective
              rw [Finset.sum_congr rfl (fun k _ => hk k)]
              simp only [demandLoad, supplyLoad, Fintype.sum_sum_type, hR, Finset.mul_sum, add_mul,
                Finset.sum_add_distrib, mul_add]
              have e1 : ∑ i : D₁, ∑ j : S, I.ŵ₁ i * x (Sum.inl i) j =
                  ∑ j : S, ∑ i : D₁, I.ŵ₁ i * x (Sum.inl i) j := Finset.sum_comm
              have e2 : ∑ k : D₂, ∑ j : S, c k * x (Sum.inr k) j =
                  ∑ j : S, ∑ k : D₂, c k * x (Sum.inr k) j := Finset.sum_comm
              have e3 : ∑ j : S, ∑ i : D₁, I.w j * x (Sum.inl i) j =
                  ∑ j : S, ∑ i : D₁, I.w j * x (Sum.inl i) j := rfl
              linarith [e1, e2, e3]
            have hfin : earObjective I x / 2 ≤ r.efficiency := by
              rw [← Finset.sum_div] at hval
              rw [hEARv, ← hval]; exact hALG
            linarith
          · intro δ hδ
            have bound_int : ∀ {α : Type} [MeasurableSpace α] (μ : Measure α) (f h : α → ℝ),
                (∀ x, f x ≤ h x) → Integrable h μ → 0 ≤ ∫ x, h x ∂μ → ∫ x, f x ∂μ ≤ ∫ x, h x ∂μ := by
              intro α _ μ f h hfh hh h0
              by_cases hf : Integrable f μ
              · exact integral_mono hf hh hfh
              · rw [integral_undef hf]; exact h0
            set ε : ℝ := 2 * δ / (1 + 2 * δ) with hε
            set K : ℝ := 1 / (2 * δ) with hK
            set N : ℝ := K / ε with hN
            have hε0 : 0 < ε := by positivity
            have hε1 : ε < 1 := by rw [hε, div_lt_one (by positivity)]; linarith
            have hK0 : 0 < K := by positivity
            have hN0 : 0 < N := by positivity
            have hεe : ε * (1 + 2 * δ) = 2 * δ := by rw [hε]; field_simp
            have hKe : K * (2 * δ) = 1 := by rw [hK]; field_simp
            have hNe : N * ε = K := by rw [hN]; field_simp
            clear_value ε K N
            let ν : Measure ℝ := ENNReal.ofReal (1 - ε) • (volume.restrict (Set.Ioc 0 1)) +
              ENNReal.ofReal ε • (volume.restrict (Set.Ioc N (N+1)))
            have hνprob : IsProbabilityMeasure ν := by
              constructor
              simp only [ν, Measure.add_apply, Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ,
                Set.univ_inter, Real.volume_Ioc, smul_eq_mul]
              rw [show N + 1 - N = 1 by ring, sub_zero, ENNReal.ofReal_one, mul_one, mul_one,
                ← ENNReal.ofReal_add (by linarith) hε0.le]
              simp
            have hνneg : ν (Set.Iio 0) = 0 := by
              simp only [ν, Measure.add_apply, Measure.smul_apply, Measure.restrict_apply measurableSet_Iio,
                smul_eq_mul]
              have h1 : Set.Iio (0:ℝ) ∩ Set.Ioc 0 1 = ∅ := by
                ext x; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioc, Set.mem_empty_iff_false,
                  iff_false, not_and]; intro h1 h2; linarith
              have h2 : Set.Iio (0:ℝ) ∩ Set.Ioc N (N+1) = ∅ := by
                ext x; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioc, Set.mem_empty_iff_false,
                  iff_false, not_and]; intro h1 h2; linarith
              rw [h1, h2]; simp
            have hνns : NullSingletonClass ν := by
              refine ⟨fun x => ?_⟩
              simp only [ν, Measure.add_apply, Measure.smul_apply, smul_eq_mul, measure_singleton, mul_zero,
                add_zero]
            have hint1 : ∀ (a b : ℝ) (g : ℝ → ℝ), Continuous g → Integrable g (volume.restrict (Set.Ioc a b)) := by
              intro a b g hg
              exact (hg.integrableOn_Icc (a := a) (b := b)).mono_set Set.Ioc_subset_Icc_self
            have hνint : ∀ g : ℝ → ℝ, Continuous g → Integrable g ν := by
              intro g hg
              exact ((hint1 0 1 g hg).smul_measure ENNReal.ofReal_ne_top).add_measure
                ((hint1 N (N+1) g hg).smul_measure ENNReal.ofReal_ne_top)
            have hνsplit : ∀ g : ℝ → ℝ, Integrable g (volume.restrict (Set.Ioc 0 1)) →
                Integrable g (volume.restrict (Set.Ioc N (N+1))) →
                ∫ x, g x ∂ν = (1 - ε) * (∫ x in Set.Ioc 0 1, g x) + ε * (∫ x in Set.Ioc N (N+1), g x) := by
              intro g h1 h2
              rw [integral_add_measure (h1.smul_measure ENNReal.ofReal_ne_top)
                (h2.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
                ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal hε0.le]
              simp only [smul_eq_mul]
            have hmean : ∫ x, x ∂ν = K + 1 / 2 := by
              rw [hνsplit (fun x => x) (hint1 _ _ _ continuous_id) (hint1 _ _ _ continuous_id),
                ← intervalIntegral.integral_of_le zero_le_one,
                ← intervalIntegral.integral_of_le (by linarith : N ≤ N + 1), integral_id]
              norm_num [integral_id]
              linear_combination hNe
            have hνae : ∀ᵐ x ∂ν, 0 ≤ x := by
              rw [ae_iff]
              have : {a : ℝ | ¬ 0 ≤ a} = Set.Iio 0 := by ext a; simp
              rw [this]; exact hνneg
            have habs : ∫ x, |x| ∂ν = K + 1 / 2 := by
              rw [← hmean]; apply integral_congr_ae
              filter_upwards [hνae] with x hx using abs_of_nonneg hx
            let F : ProbabilityMeasure ℝ := ⟨ν, hνprob⟩
            let I : MPInstance (Fin 1) (Fin 1) (Fin 1) :=
              { E := fun _ _ => True, w := fun _ => 0, ŵ₁ := fun _ => K, F := fun _ => F,
                w_nonneg := fun _ => le_rfl, ŵ₁_nonneg := fun _ => hK0.le, F_nonneg := fun _ => hνneg }
            have hIF : ∀ i, (I.F i : Measure ℝ) = ν := fun _ => rfl
            have hreg : I.Regular := by
              intro i
              rw [hIF]
              exact ⟨hνns, hνint _ continuous_id⟩
            -- transfer integrals from valueLaw to ν
            have hmp : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) ℝ).symm ν (valueLaw I) := by
              have := (measurePreserving_funUnique ν (Fin 1)).symm
              exact this
            have htrans : ∀ g : (Fin 1 → ℝ) → ℝ, ∫ v, g v ∂(valueLaw I) = ∫ x, g (fun _ => x) ∂ν := by
              intro g
              rw [← hmp.integral_comp']
              rfl
            have htransI : ∀ g : (Fin 1 → ℝ) → ℝ, Integrable g (valueLaw I) ↔ Integrable (fun x => g (fun _ => x)) ν := by
              intro g
              rw [← hmp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)]
              rfl
            have hsumle : ∀ (f : (Fin 1 ⊕ Fin 1) × Fin 1 → ℝ) (M : Finset ((Fin 1 ⊕ Fin 1) × Fin 1)),
                ∑ e ∈ M, f e ≤ ∑ e, |f e| := fun f M =>
              (Finset.sum_le_sum fun e _ => le_abs_self _).trans
                (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ M) (fun _ _ _ => abs_nonneg _))
            have huniv : ∀ f : (Fin 1 ⊕ Fin 1) × Fin 1 → ℝ,
                ∑ e, f e = f (Sum.inl 0, 0) + f (Sum.inr 0, 0) := by
              intro f; simp [Fintype.sum_prod_type, Fintype.sum_sum_type]
            have hm1 : {((Sum.inl 0 : Fin 1 ⊕ Fin 1), (0:Fin 1))} ∈ matchings I.E Finset.univ Finset.univ := by
              simp [matchings, IsMatching, I]
            have hm2 : {((Sum.inr 0 : Fin 1 ⊕ Fin 1), (0:Fin 1))} ∈ matchings I.E Finset.univ Finset.univ := by
              simp [matchings, IsMatching, I]
            have hm0 : (∅ : Finset ((Fin 1 ⊕ Fin 1) × Fin 1)) ∈ matchings I.E Finset.univ Finset.univ := by
              simp [matchings, IsMatching]
            set G : (Fin 1 → ℝ) → ℝ := fun v => maxVWMatch I.E (offlineWeight I v) I.w Finset.univ Finset.univ
              with hG
            have hGle : ∀ v, G v ≤ K + |v 0| := by
              intro v
              apply Finset.sup'_le
              intro M _
              refine (hsumle _ M).trans (le_of_eq ?_)
              rw [huniv]; simp [offlineWeight, I, abs_of_pos hK0]
            have hG0 : ∀ v, 0 ≤ G v := by
              intro v
              have := Finset.le_sup' (vwWeight (offlineWeight I v) I.w) hm0
              refine le_trans ?_ this; simp [vwWeight]
            have hGK : ∀ v, K ≤ G v := by
              intro v
              have := Finset.le_sup' (vwWeight (offlineWeight I v) I.w) hm1
              refine le_trans ?_ this; simp [vwWeight, offlineWeight, I]
            have hGv : ∀ v, v 0 ≤ G v := by
              intro v
              have := Finset.le_sup' (vwWeight (offlineWeight I v) I.w) hm2
              refine le_trans ?_ this; simp [vwWeight, offlineWeight, I]
            have hGmeas : Measurable (fun x : ℝ => G (fun _ => x)) := by
              have : (fun x : ℝ => G (fun _ => x)) = (matchings I.E Finset.univ Finset.univ).sup'
                  (matchings_nonempty _ _ _) (fun M x => vwWeight (offlineWeight I (fun _ => x)) I.w M) := by
                ext x; simp [hG, maxVWMatch, Finset.sup'_apply]
              rw [this]
              apply Finset.measurable_sup'
              intro M _
              apply Finset.measurable_sum
              intro e _
              rcases e with ⟨d | d, j⟩
              · simp [offlineWeight, I]
              · simp [offlineWeight, I]; exact measurable_id
            have hGint : ∀ a b : ℝ, Integrable (fun x : ℝ => G (fun _ => x)) (volume.restrict (Set.Ioc a b)) := by
              intro a b
              refine Integrable.mono' (hint1 a b (fun x => K + |x|) (by fun_prop)) hGmeas.aestronglyMeasurable
                (Filter.Eventually.of_forall fun x => ?_)
              rw [Real.norm_eq_abs, abs_of_nonneg (hG0 _)]
              exact hGle _
            have hOPT : (1 - ε) * K + ε * (N + 1 / 2) ≤ optOfflineMP I := by
              have h1 : optOfflineMP I = ∫ v, G v ∂(valueLaw I) := rfl
              rw [h1, htrans, hνsplit _ (hGint 0 1) (hGint N (N+1))]
              have e1 : K ≤ ∫ x in Set.Ioc 0 1, G (fun _ => x) := by
                have := integral_mono (hint1 0 1 (fun _ => K) continuous_const) (hGint 0 1) (fun x => hGK _)
                simpa using this
              have e2 : N + 1 / 2 ≤ ∫ x in Set.Ioc N (N+1), G (fun _ => x) := by
                have := integral_mono (hint1 N (N+1) (fun x => x) continuous_id) (hGint N (N+1))
                  (fun x => hGv (fun _ => x))
                rw [← intervalIntegral.integral_of_le (by linarith : N ≤ N + 1)] at this
                norm_num [integral_id] at this
                linarith
              have := mul_le_mul_of_nonneg_left e1 (by linarith : (0:ℝ) ≤ 1 - ε)
              have := mul_le_mul_of_nonneg_left e2 hε0.le
              linarith
            have hP : IsProbabilityMeasure (valueLaw I) := by unfold valueLaw; infer_instance
            have hpol : ∀ π : DetPolicy I, π.efficiency ≤ K + 1 / 2 := by
              intro π
              have hw0 : ∀ M : Finset ((Fin 1 ⊕ Fin 1) × Fin 1), weight I.w M = 0 := by
                intro M; simp [weight, I]
              by_cases h : ((Sum.inl 0 : Fin 1 ⊕ Fin 1), (0 : Fin 1)) ∈ π.M₁
              · have hM2 : ∀ A, π.M₂ A = ∅ := by
                  intro A
                  by_contra hne
                  obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr hne
                  have := ((π.M₂_matching A).1 e he).2.2
                  have h0 : (0 : Fin 1) ∈ matchedSupply π.M₁ := by
                    simp only [matchedSupply, Finset.mem_image]; exact ⟨_, h, rfl⟩
                  have he2 : e.2 = 0 := Subsingleton.elim _ _
                  rw [he2] at this
                  simp [h0] at this
                have hpt : ∀ v, marketEff I π.M₁ π.M₂ π.p v ≤ K := by
                  intro v
                  simp only [marketEff, hM2, Finset.sum_empty, add_zero, Finset.union_empty, hw0]
                  refine (hsumle _ _).trans (le_of_eq ?_)
                  rw [huniv]; simp [I, abs_of_pos hK0]
                have := bound_int (valueLaw I) _ (fun _ => K) hpt (integrable_const K)
                  (by rw [integral_const]; simp only [probReal_univ, one_smul]; exact hK0.le)
                unfold DetPolicy.efficiency
                refine this.trans ?_
                simp
              · have hM1 : π.M₁ = ∅ := by
                  by_contra hne
                  obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr hne
                  have := (π.M₁_matching.1 e he).2.1
                  simp only [firstStage, Finset.mem_image] at this
                  obtain ⟨a, _, ha⟩ := this
                  have : e = ((Sum.inl 0 : Fin 1 ⊕ Fin 1), (0 : Fin 1)) := by
                    rcases e with ⟨e1, e2⟩
                    simp only at ha
                    rw [← ha, Subsingleton.elim a 0, Subsingleton.elim e2 0]
                  exact h (this ▸ he)
                have hpt : ∀ v, marketEff I π.M₁ π.M₂ π.p v ≤ |v 0| := by
                  intro v
                  simp only [marketEff, hM1, Finset.sum_empty, zero_add, hw0, add_zero]
                  refine (hsumle _ _).trans (le_of_eq ?_)
                  rw [huniv]; simp
                have hi : Integrable (fun v : Fin 1 → ℝ => |v 0|) (valueLaw I) := by
                  rw [htransI]; exact hνint _ continuous_abs
                have := bound_int (valueLaw I) _ (fun v => |v 0|) hpt hi
                  (integral_nonneg fun _ => abs_nonneg _)
                unfold DetPolicy.efficiency
                refine this.trans (le_of_eq ?_)
                rw [htrans]; exact habs
            have hOPTpos : 0 < optOfflineMP I := by
              have : 0 < (1 - ε) * K + ε * (N + 1 / 2) := by
                have := mul_pos (by linarith : (0:ℝ) < 1 - ε) hK0
                have := mul_pos hε0 (by linarith : (0:ℝ) < N + 1 / 2)
                linarith
              linarith
            refine ⟨1, 1, 1, I, hreg, hOPTpos, ?_⟩
            intro Ω _ μ _ π
            have hfin : K + 1 / 2 ≤ (1 / 2 + δ) * optOfflineMP I := by
              have h1 := mul_le_mul_of_nonneg_left hOPT (by linarith : (0:ℝ) ≤ 1 / 2 + δ)
              have h2 : (1 / 2 + δ) * ((1 - ε) * K + ε * (N + 1 / 2)) = K + 1 / 2 + (1 / 2 + δ) * ε / 2 := by
                linear_combination (1 / 2 + δ) * hNe - (K / 2) * hεe + (1 / 2) * hKe
              have h3 : 0 ≤ (1 / 2 + δ) * ε / 2 := by positivity
              linarith
            have := bound_int μ (fun ω => (π ω).efficiency) (fun _ => K + 1 / 2) (fun ω => hpol (π ω))
              (integrable_const _) (by simp; linarith)
            refine this.trans ?_
            simpa using hfin
