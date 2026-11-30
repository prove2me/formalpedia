-- Prove2me | solution 1 for ArapostathisAC.VanishingDiscount.Supplement.theorem_4_1
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:11:40.094245+00:00
-- url     : https://prove2.me/submissions/4d3b7b17-222a-4421-8016-ca931264d5e0

import Mathlib
import Definitions.hex_44.hex_8c.Def_BlackwellDiscreteDP_NearOne_LimitMatrix
import Definitions.hex_90.hex_14.Def_ArapostathisAC_CanonicalTriplet_CMP
import Definitions.hex_b6.hex_06.Def_ArapostathisAC_VanishingDiscount_Supplement_BorelCriteria
import Definitions.hex_6e.hex_7d.Def_ArapostathisAC_VanishingDiscount_Supplement_FiniteChain

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open scoped ENNReal
open ArapostathisAC.CanonicalTriplet BlackwellDiscreteDP.NearOne

open ArapostathisAC
open ArapostathisAC.VanishingDiscount
open ArapostathisAC.VanishingDiscount.Supplement

/-- Theorem 4.1 (p. 294). Finite state space `S` (`k = |S|` states); `f ∈ Π_SD` with transition
matrix `P = P(f)`, cost vector `c = c(f)`, Cesàro limit `P* = lim_N N⁻¹ ∑_{n<N} Pⁿ`, and
average cost vector `J(f) = (J(i, f))_i`. Then the Cesàro means converge to `P*`,
`I − P + P*` is invertible, and
(i) `J(f) = P* c(f)`;
(ii) the number of linearly independent equations in `(I − P)w = c − J(f)`, the rank of `I − P`,
is `k` minus the number of closed communicating classes of `P`;
(iii) `v = J(f)` and `w = w(f) := (I − P + P*)⁻¹ (I − P*) c(f)` solve (4.1) `(I − P)w = c − v` and
(4.2) `P* w = 0`;
(iv) `J(f)` is constant on every closed communicating class, and `v = J(f)`, `w = w(f)` are the
unique solutions of (4.1)–(4.2) with `v` constant on every closed communicating class and
`v(s) = J(s, f)` at every transient state `s`. -/
theorem solution {S A : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S]
    [MeasurableSingletonClass S] [StandardBorelSpace S]
    [TopologicalSpace A] [MeasurableSpace A] [BorelSpace A]
    (M : BorelCMP S A) (f : StationaryPolicy M) :
    Tendsto (cesaroMean (sdMatrix M f)) atTop (𝓝 (limitMatrix (sdMatrix M f))) ∧
    IsUnit (1 - sdMatrix M f + limitMatrix (sdMatrix M f)) ∧
    (∀ i, avgCost M f.toPolicy i =
      ENNReal.ofReal ((limitMatrix (sdMatrix M f) *ᵥ sdCost M f) i)) ∧
    (1 - sdMatrix M f).rank = Fintype.card S - numClosedClasses (sdMatrix M f) ∧
    ((1 - sdMatrix M f) *ᵥ
        (((1 - sdMatrix M f + limitMatrix (sdMatrix M f))⁻¹ * (1 - limitMatrix (sdMatrix M f)))
          *ᵥ sdCost M f) =
        sdCost M f - fun i => (avgCost M f.toPolicy i).toReal) ∧
    (limitMatrix (sdMatrix M f) *ᵥ
        (((1 - sdMatrix M f + limitMatrix (sdMatrix M f))⁻¹ * (1 - limitMatrix (sdMatrix M f)))
          *ᵥ sdCost M f) = 0) ∧
    (∀ s s', IsEssential (sdMatrix M f) s → Communicates (sdMatrix M f) s s' →
      avgCost M f.toPolicy s = avgCost M f.toPolicy s') ∧
    (∀ v w : S → ℝ, (1 - sdMatrix M f) *ᵥ w = sdCost M f - v →
      limitMatrix (sdMatrix M f) *ᵥ w = 0 →
      (∀ s s', IsEssential (sdMatrix M f) s → Communicates (sdMatrix M f) s s' → v s = v s') →
      (∀ s, ¬ IsEssential (sdMatrix M f) s → v s = (avgCost M f.toPolicy s).toReal) →
      v = (fun i => (avgCost M f.toPolicy i).toReal) ∧
        w = ((1 - sdMatrix M f + limitMatrix (sdMatrix M f))⁻¹ *
          (1 - limitMatrix (sdMatrix M f))) *ᵥ sdCost M f) := by
            have keyA : ∀ P : Matrix S S ℝ, (∀ i j, 0 ≤ P i j) → (∀ i, ∑ j, P i j = 1) →
                Tendsto (cesaroMean P) atTop (𝓝 (limitMatrix P)) ∧ limitMatrix P * P = limitMatrix P ∧
                P * limitMatrix P = limitMatrix P ∧ limitMatrix P * limitMatrix P = limitMatrix P ∧
                (∀ i j, 0 ≤ limitMatrix P i j) ∧ (∀ i, ∑ j, limitMatrix P i j = 1) ∧
                (∀ i j, limitMatrix P i j ≠ 0 → ∃ m, 0 < (P ^ m) i j) := by
              intro P hP0 hP1
              have hPow : ∀ m : ℕ, (∀ i j, 0 ≤ (P ^ m) i j) ∧ ∀ i, ∑ j, (P ^ m) i j = 1 := by
                intro m
                induction m with
                | zero => exact ⟨fun i j => by simp [Matrix.one_apply]; split_ifs <;> norm_num,
                    fun i => by simp [Matrix.one_apply]⟩
                | succ m ih =>
                  refine ⟨fun i j => ?_, fun i => ?_⟩
                  · rw [pow_succ, Matrix.mul_apply]
                    exact Finset.sum_nonneg fun k _ => mul_nonneg (ih.1 i k) (hP0 k j)
                  · simp_rw [pow_succ, Matrix.mul_apply]
                    rw [Finset.sum_comm]
                    simp_rw [← Finset.mul_sum, hP1, mul_one]
                    exact ih.2 i
              have hC : ∀ N i j, 0 ≤ cesaroMean P N i j ∧ cesaroMean P N i j ≤ 1 := by
                intro N i j
                have hN : (0:ℝ) < (N:ℝ) + 1 := by positivity
                have hsum : cesaroMean P N i j = ((N:ℝ)+1)⁻¹ * ∑ k ∈ Finset.range (N+1), (P ^ k) i j := by
                  simp [cesaroMean, Matrix.sum_apply]
                have hle : ∀ k, (P ^ k) i j ≤ 1 := fun k => by
                  rw [← (hPow k).2 i]
                  exact Finset.single_le_sum (fun l _ => (hPow k).1 i l) (Finset.mem_univ j)
                rw [hsum]
                refine ⟨mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ => (hPow k).1 i j), ?_⟩
                rw [inv_mul_le_iff₀ hN]
                calc ∑ k ∈ Finset.range (N+1), (P ^ k) i j ≤ ∑ k ∈ Finset.range (N+1), (1:ℝ) :=
                      Finset.sum_le_sum fun k _ => hle k
                  _ = (N:ℝ) + 1 := by simp
                  _ = ((N:ℝ)+1) * 1 := by ring
              -- telescoping
              have hTel : ∀ N, cesaroMean P N * P - cesaroMean P N = ((N:ℝ)+1)⁻¹ • (P ^ (N+1) - 1) ∧
                  P * cesaroMean P N - cesaroMean P N = ((N:ℝ)+1)⁻¹ • (P ^ (N+1) - 1) := by
                intro N
                have h1 : (∑ k ∈ Finset.range (N + 1), P ^ k) * P = ∑ k ∈ Finset.range (N + 1), P ^ (k+1) := by
                  rw [Finset.sum_mul]; simp_rw [pow_succ]
                have h2 : P * (∑ k ∈ Finset.range (N + 1), P ^ k) = ∑ k ∈ Finset.range (N + 1), P ^ (k+1) := by
                  rw [Finset.mul_sum]; simp_rw [pow_succ']
                have h3 : ∑ k ∈ Finset.range (N + 1), P ^ (k+1) - ∑ k ∈ Finset.range (N + 1), P ^ k
                    = P ^ (N+1) - 1 := by
                  rw [Finset.sum_range_succ, Finset.sum_range_succ' (fun k => P ^ k)]; simp only [pow_zero]; abel
                constructor
                · simp only [cesaroMean, Matrix.smul_mul, h1, ← smul_sub, h3]
                · simp only [cesaroMean, Matrix.mul_smul, h2, ← smul_sub, h3]
              have hPowB : ∀ m i j, |(P ^ m) i j| ≤ 1 := fun m i j => by
                rw [abs_of_nonneg ((hPow m).1 i j), ← (hPow m).2 i]
                exact Finset.single_le_sum (fun l _ => (hPow m).1 i l) (Finset.mem_univ j)
              have hTel0 : Tendsto (fun N : ℕ => ((N:ℝ)+1)⁻¹ • (P ^ (N+1) - 1)) atTop (𝓝 0) := by
                refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
                simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
                have hb : ∀ N : ℕ, |(P ^ (N+1) - 1 : Matrix S S ℝ) i j| ≤ 2 := fun N => by
                  rw [Matrix.sub_apply]
                  have := hPowB (N+1) i j
                  have h1 : |(1 : Matrix S S ℝ) i j| ≤ 1 := by
                    rw [Matrix.one_apply]; split_ifs <;> simp
                  calc _ ≤ |(P ^ (N+1)) i j| + |(1 : Matrix S S ℝ) i j| := abs_sub _ _
                    _ ≤ 2 := by linarith
                have hinv : Tendsto (fun N : ℕ => ((N:ℝ)+1)⁻¹) atTop (𝓝 0) :=
                  tendsto_one_div_add_atTop_nhds_zero_nat.congr (fun N => by simp)
                have := hinv.mul_const 2
                rw [zero_mul] at this
                refine squeeze_zero_norm (fun N => ?_) this
                rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0:ℝ) < ((N:ℝ)+1)⁻¹)]
                exact mul_le_mul_of_nonneg_left (by simpa using hb N) (by positivity)
              -- cluster points
              set K : Set (Matrix S S ℝ) := Set.pi Set.univ (fun _ => Set.pi Set.univ (fun _ => Set.Icc (0:ℝ) 1))
              have hK : IsCompact K := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
              have hmem : ∀ N, cesaroMean P N ∈ K := fun N i _ j _ => hC N i j
              have hcmR : ∀ X : Matrix S S ℝ, X * P = X → ∀ N, X * cesaroMean P N = X := by
                intro X hX N
                have hk : ∀ k : ℕ, X * P ^ k = X := by
                  intro k; induction k with
                  | zero => simp
                  | succ k ih => rw [pow_succ, ← Matrix.mul_assoc, ih, hX]
                simp only [cesaroMean, Matrix.mul_smul, Finset.mul_sum, hk, Finset.sum_const,
                  Finset.card_range]
                rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
                rw [show ((N:ℝ)+1)⁻¹ * ((N+1 : ℕ) : ℝ) = 1 by push_cast; field_simp, one_smul]
              have hcmL : ∀ X : Matrix S S ℝ, P * X = X → ∀ N, cesaroMean P N * X = X := by
                intro X hX N
                have hk : ∀ k : ℕ, P ^ k * X = X := by
                  intro k; induction k with
                  | zero => simp
                  | succ k ih => rw [pow_succ', Matrix.mul_assoc, ih, hX]
                simp only [cesaroMean, Matrix.smul_mul, Finset.sum_mul, hk, Finset.sum_const,
                  Finset.card_range]
                rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
                rw [show ((N:ℝ)+1)⁻¹ * ((N+1 : ℕ) : ℝ) = 1 by push_cast; field_simp, one_smul]
              have hfix : ∀ X, ∀ ψ : ℕ → ℕ, StrictMono ψ → Tendsto (cesaroMean P ∘ ψ) atTop (𝓝 X) →
                  X * P = X ∧ P * X = X := by
                intro X ψ hψ hX
                have hT := hTel0.comp hψ.tendsto_atTop
                constructor
                · have h1 : Tendsto (fun n => cesaroMean P (ψ n) * P - cesaroMean P (ψ n)) atTop
                      (𝓝 (X * P - X)) := (hX.mul_const P).sub hX
                  have h2 : Tendsto (fun n => cesaroMean P (ψ n) * P - cesaroMean P (ψ n)) atTop (𝓝 0) := by
                    refine hT.congr fun n => ?_
                    simp only [Function.comp_apply]; rw [(hTel (ψ n)).1]
                  exact sub_eq_zero.1 (tendsto_nhds_unique h1 h2)
                · have h1 : Tendsto (fun n => P * cesaroMean P (ψ n) - cesaroMean P (ψ n)) atTop
                      (𝓝 (P * X - X)) := (hX.const_mul P).sub hX
                  have h2 : Tendsto (fun n => P * cesaroMean P (ψ n) - cesaroMean P (ψ n)) atTop (𝓝 0) := by
                    refine hT.congr fun n => ?_
                    simp only [Function.comp_apply]; rw [(hTel (ψ n)).2]
                  exact sub_eq_zero.1 (tendsto_nhds_unique h1 h2)
              haveI : FirstCountableTopology (Matrix S S ℝ) := inferInstanceAs (FirstCountableTopology (S → S → ℝ))
              obtain ⟨Q0, -, ψ0, hψ0, hQ0⟩ := hK.tendsto_subseq hmem
              have huniq : ∀ X ∈ K, MapClusterPt X atTop (cesaroMean P) → X = Q0 := by
                intro X _ hX
                obtain ⟨ψ, hψ, hXψ⟩ := hX.tendsto_subseq
                obtain ⟨hX1, hX2⟩ := hfix X ψ hψ hXψ
                obtain ⟨hQ1, hQ2⟩ := hfix Q0 ψ0 hψ0 hQ0
                -- Q0 * X = Q0 : Q0 * u = Q0, along X's subsequence
                have e1 : Q0 * X = Q0 := by
                  have : Tendsto (fun n => Q0 * cesaroMean P (ψ n)) atTop (𝓝 (Q0 * X)) := hXψ.const_mul Q0
                  exact tendsto_nhds_unique this (tendsto_const_nhds.congr fun n => (hcmR Q0 hQ1 _).symm)
                have e2 : Q0 * X = X := by
                  have : Tendsto (fun n => cesaroMean P (ψ0 n) * X) atTop (𝓝 (Q0 * X)) := hQ0.mul_const X
                  exact tendsto_nhds_unique this (tendsto_const_nhds.congr fun n => (hcmL X hX2 _).symm)
                rw [← e2, e1]
              have hlim := hK.tendsto_nhds_of_unique_mapClusterPt (Eventually.of_forall hmem) huniq
              have hQ : limitMatrix P = Q0 := by rw [limitMatrix, hlim.limUnder_eq]
              rw [hQ]
              obtain ⟨hQ1, hQ2⟩ := hfix Q0 ψ0 hψ0 hQ0
              have hent : ∀ i j, Tendsto (fun N => cesaroMean P N i j) atTop (𝓝 (Q0 i j)) := fun i j =>
                (hlim.apply_nhds i).apply_nhds j
              refine ⟨hlim, hQ1, hQ2, ?_, fun i j => ge_of_tendsto' (hent i j) fun N => (hC N i j).1, ?_, ?_⟩
              · exact tendsto_nhds_unique (hlim.const_mul Q0)
                  (tendsto_const_nhds.congr fun n => (hcmR Q0 hQ1 _).symm)
              · intro i
                have : Tendsto (fun N => ∑ j, cesaroMean P N i j) atTop (𝓝 (∑ j, Q0 i j)) :=
                  tendsto_finsetSum _ fun j _ => hent i j
                refine tendsto_nhds_unique this (tendsto_const_nhds.congr fun N => ?_)
                simp only [cesaroMean, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, ← Finset.mul_sum]
                rw [Finset.sum_comm]; simp only [(hPow _).2 i, Finset.sum_const, Finset.card_range]
                rw [nsmul_eq_mul]; push_cast; field_simp
              · intro i j hij
                by_contra hne
                push Not at hne
                have h0 : ∀ m, (P ^ m) i j = 0 := fun m => le_antisymm (hne m) ((hPow m).1 i j)
                apply hij
                refine tendsto_nhds_unique (hent i j) (tendsto_const_nhds.congr fun N => ?_)
                simp [cesaroMean, Matrix.sum_apply, h0]
            have keyB : ∀ (P Q : Matrix S S ℝ), (∀ i j, 0 ≤ P i j) → (∀ i, ∑ j, P i j = 1) →
                Tendsto (cesaroMean P) atTop (𝓝 Q) →
                Q * P = Q → P * Q = Q → Q * Q = Q → (∀ i, ∑ j, Q i j = 1) →
                (∀ i j, Q i j ≠ 0 → ∃ m, 0 < (P ^ m) i j) → ∀ (c : S → ℝ),
                IsUnit (1 - P + Q) ∧ (1 - P).rank = Fintype.card S - numClosedClasses P ∧
                ((1 - P) *ᵥ (((1 - P + Q)⁻¹ * (1 - Q)) *ᵥ c) = c - Q *ᵥ c) ∧
                (Q *ᵥ (((1 - P + Q)⁻¹ * (1 - Q)) *ᵥ c) = 0) ∧
                (∀ s s', IsEssential P s → Communicates P s s' → (Q *ᵥ c) s = (Q *ᵥ c) s') ∧
                (∀ v w : S → ℝ, (1 - P) *ᵥ w = c - v → Q *ᵥ w = 0 →
                  (∀ s s', IsEssential P s → Communicates P s s' → v s = v s') →
                  (∀ s, ¬ IsEssential P s → v s = (Q *ᵥ c) s) →
                  v = Q *ᵥ c ∧ w = ((1 - P + Q)⁻¹ * (1 - Q)) *ᵥ c) := by
              intro P Q hP0 hP1 htend hQP hPQ hQQ hQ1 hQr c
              classical
              have hPow : ∀ m : ℕ, (∀ i j, 0 ≤ (P ^ m) i j) ∧ ∀ i, ∑ j, (P ^ m) i j = 1 := by
                intro m
                induction m with
                | zero => exact ⟨fun i j => by simp [Matrix.one_apply]; split_ifs <;> norm_num,
                    fun i => by simp [Matrix.one_apply]⟩
                | succ m ih =>
                  refine ⟨fun i j => ?_, fun i => ?_⟩
                  · rw [pow_succ, Matrix.mul_apply]
                    exact Finset.sum_nonneg fun k _ => mul_nonneg (ih.1 i k) (hP0 k j)
                  · simp_rw [pow_succ, Matrix.mul_apply]
                    rw [Finset.sum_comm]
                    simp_rw [← Finset.mul_sum, hP1, mul_one]
                    exact ih.2 i
              have hRrefl : ∀ i, Reaches P i i := fun i => ⟨0, by simp⟩
              have hRtrans : ∀ i k j, Reaches P i k → Reaches P k j → Reaches P i j := by
                rintro i k j ⟨m, hm⟩ ⟨n, hn⟩
                refine ⟨m + n, ?_⟩
                rw [pow_add, Matrix.mul_apply]
                exact lt_of_lt_of_le (mul_pos hm hn)
                  (Finset.single_le_sum (f := fun l => (P ^ m) i l * (P ^ n) l j)
                    (fun l _ => mul_nonneg ((hPow m).1 i l) ((hPow n).1 l j)) (Finset.mem_univ k))
              have hCtrans : ∀ i k j, Communicates P i k → Communicates P k j → Communicates P i j :=
                fun i k j h1 h2 => ⟨hRtrans _ _ _ h1.1 h2.1, hRtrans _ _ _ h2.2 h1.2⟩
              have hHarm : ∀ g : S → ℝ, P *ᵥ g = g → ∀ m : ℕ, P ^ m *ᵥ g = g := by
                intro g hg m
                induction m with
                | zero => simp
                | succ m ih => rw [pow_succ, ← Matrix.mulVec_mulVec, hg, ih]
              have hmax : ∀ g : S → ℝ, P *ᵥ g = g → ∀ i0, (∀ j, Reaches P i0 j → g j ≤ g i0) →
                  ∀ j, Reaches P i0 j → g j = g i0 := by
                intro g hg i0 hle j ⟨m, hm⟩
                have hsum : ∑ l, (P ^ m) i0 l * (g i0 - g l) = 0 := by
                  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, (hPow m).2 i0, one_mul]
                  have := congrFun (hHarm g hg m) i0
                  simp only [Matrix.mulVec, dotProduct] at this
                  rw [this, sub_self]
                have hnn : ∀ l ∈ Finset.univ, 0 ≤ (P ^ m) i0 l * (g i0 - g l) := by
                  intro l _
                  rcases ((hPow m).1 i0 l).lt_or_eq with h | h
                  · exact mul_nonneg h.le (sub_nonneg.2 (hle l ⟨m, h⟩))
                  · rw [← h, zero_mul]
                have := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hsum j (Finset.mem_univ j)
                rcases mul_eq_zero.1 this with h | h
                · exact absurd h hm.ne'
                · linarith
              have hClassConst : ∀ g : S → ℝ, P *ᵥ g = g → ∀ s s', IsEssential P s →
                  Communicates P s s' → g s = g s' := by
                intro g hg s s' hs hss'
                obtain ⟨i0, hi0C, hi0max⟩ := Finset.exists_max_image (Finset.univ.filter (Communicates P s))
                  g ⟨s, by simp [Communicates, hRrefl]⟩
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi0C hi0max
                have hreachC : ∀ j, Reaches P i0 j → Communicates P s j := by
                  intro j hj
                  have hsj := hRtrans _ _ _ hi0C.1 hj
                  exact ⟨hsj, hs j hsj⟩
                have h1 := hmax g hg i0 (fun j hj => hi0max j (hreachC j hj)) s hi0C.2
                have h2 := hmax g hg i0 (fun j hj => hi0max j (hreachC j hj)) s'
                  (hRtrans _ _ _ hi0C.2 hss'.1)
                rw [h1, h2]
              have hExEss : ∀ i, ∃ e, IsEssential P e ∧ Reaches P i e := by
                intro i
                obtain ⟨e, he, hemin⟩ := Finset.exists_min_image (Finset.univ.filter (Reaches P i))
                  (fun k => (Finset.univ.filter (Reaches P k)).card) ⟨i, by simp [hRrefl]⟩
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he hemin
                refine ⟨e, fun j hj => ?_, he⟩
                have hsub : Finset.univ.filter (Reaches P j) ⊆ Finset.univ.filter (Reaches P e) := by
                  intro k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                  exact hRtrans _ _ _ hj
                have heq := Finset.eq_of_subset_of_card_le hsub (hemin j (hRtrans _ _ _ he hj))
                have : e ∈ Finset.univ.filter (Reaches P j) := by rw [heq]; simp [hRrefl]
                simpa using this
              have hZeroLe : ∀ g : S → ℝ, P *ᵥ g = g → (∀ e, IsEssential P e → g e = 0) → ∀ i, g i ≤ 0 := by
                intro g hg hz i
                obtain ⟨i0, -, hi0⟩ := Finset.exists_max_image Finset.univ g ⟨i, Finset.mem_univ _⟩
                obtain ⟨e, he, hre⟩ := hExEss i0
                have := hmax g hg i0 (fun j _ => hi0 j (Finset.mem_univ _)) e hre
                have h2 := hi0 i (Finset.mem_univ _)
                rw [hz e he] at this; linarith
              have hZero : ∀ g : S → ℝ, P *ᵥ g = g → (∀ e, IsEssential P e → g e = 0) → g = 0 := by
                intro g hg hz
                funext i
                have h1 := hZeroLe g hg hz i
                have h2 := hZeroLe (-g) (by rw [Matrix.mulVec_neg, hg]) (fun e he => by simp [hz e he]) i
                simp at h2; simp; linarith
              have hQv : ∀ g : S → ℝ, P *ᵥ g = g → Q *ᵥ g = g := by
                intro g hg
                have hc : ∀ N, cesaroMean P N *ᵥ g = g := by
                  intro N
                  simp only [cesaroMean, Matrix.smul_mulVec, Matrix.sum_mulVec, hHarm g hg, Finset.sum_const,
                    Finset.card_range]
                  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
                  rw [show ((N:ℝ)+1)⁻¹ * ((N+1 : ℕ) : ℝ) = 1 by push_cast; field_simp, one_smul]
                have : Tendsto (fun N => cesaroMean P N *ᵥ g) atTop (𝓝 (Q *ᵥ g)) :=
                  ((Continuous.matrix_mulVec continuous_id continuous_const).tendsto Q).comp htend
                exact tendsto_nhds_unique this (tendsto_const_nhds.congr fun N => (hc N).symm)
              -- invertibility
              have hQA : Q * (1 - P + Q) = Q := by
                rw [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_one, hQP, hQQ]; abel
              have hAQ : (1 - P + Q) * Q = Q := by
                rw [Matrix.add_mul, Matrix.sub_mul, Matrix.one_mul, hPQ, hQQ]; abel
              have hUnit : IsUnit (1 - P + Q) := by
                rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
                intro hdet
                obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
                have hQv0 : Q *ᵥ v = 0 := by
                  have := congrArg (Q *ᵥ ·) hv
                  simpa [Matrix.mulVec_mulVec, hQA] using this
                have hPv : P *ᵥ v = v := by
                  have := hv
                  rw [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, hQv0, add_zero,
                    sub_eq_zero] at this
                  exact this.symm
                exact hv0 ((hQv v hPv).symm.trans hQv0)
              have hdet : IsUnit (1 - P + Q).det := (Matrix.isUnit_iff_isUnit_det _).1 hUnit
              set Z := (1 - P + Q)⁻¹ with hZdef
              have hZl : Z * (1 - P + Q) = 1 := Matrix.nonsing_inv_mul _ hdet
              have hZr : (1 - P + Q) * Z = 1 := Matrix.mul_nonsing_inv _ hdet
              have hQZ : Q * Z = Q := by
                calc Q * Z = (Q * (1 - P + Q)) * Z := by rw [hQA]
                  _ = Q := by rw [Matrix.mul_assoc, hZr, Matrix.mul_one]
              have hIPZ : (1 - P) * Z = 1 - Q := by
                have : (1 - P) = (1 - P + Q) - Q := by abel
                rw [this, Matrix.sub_mul, hZr, hQZ]
              have hIQ2 : (1 - Q) * (1 - Q) = 1 - Q := by
                rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
                  Matrix.one_mul, hQQ]; abel
              have hIIIa : (1 - P) *ᵥ ((Z * (1 - Q)) *ᵥ c) = c - Q *ᵥ c := by
                rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hIPZ, hIQ2, Matrix.sub_mulVec,
                  Matrix.one_mulVec]
              have hIIIb : Q *ᵥ ((Z * (1 - Q)) *ᵥ c) = 0 := by
                rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hQZ, Matrix.mul_sub, Matrix.mul_one, hQQ,
                  sub_self, Matrix.zero_mulVec]
              have hJharm : P *ᵥ (Q *ᵥ c) = Q *ᵥ c := by rw [Matrix.mulVec_mulVec, hPQ]
              refine ⟨hUnit, ?_, hIIIa, hIIIb, fun s s' hs hss' => hClassConst _ hJharm s s' hs hss', ?_⟩
              · set E : Finset (Finset S) := (Finset.univ.filter (IsEssential P)).image
                  (fun i => Finset.univ.filter (Communicates P i)) with hE
                have hNC : numClosedClasses P = E.card := by
                  unfold numClosedClasses; rw [hE]
                set H := LinearMap.ker (Matrix.mulVecLin (1 - P)) with hH
                have hmemH : ∀ x, x ∈ H ↔ P *ᵥ x = x := by
                  intro x
                  rw [hH, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec,
                    sub_eq_zero, eq_comm]
                have hRN := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin (1 - P))
                rw [Module.finrank_fintype_fun_eq_card, ← hH] at hRN
                have hmemE : ∀ C ∈ E, ∃ e, IsEssential P e ∧ C = Finset.univ.filter (Communicates P e) := by
                  intro C hC
                  rw [hE, Finset.mem_image] at hC
                  obtain ⟨e, he, rfl⟩ := hC
                  exact ⟨e, by simpa using he, rfl⟩
                have hCsymm : ∀ i j, Communicates P i j → Communicates P j i := fun i j h => ⟨h.2, h.1⟩
                -- upper bound
                have hup : Module.finrank ℝ H ≤ E.card := by
                  let L : (S → ℝ) →ₗ[ℝ] (E → ℝ) :=
                    LinearMap.pi (fun C : E => ∑ j ∈ C.1, LinearMap.proj (R := ℝ) (φ := fun _ : S => ℝ) j)
                  have hinj : Function.Injective (L.comp H.subtype) := by
                    rw [injective_iff_map_eq_zero]
                    intro a ha
                    have hh : P *ᵥ (a : S → ℝ) = a := (hmemH a).1 a.2
                    apply Subtype.ext
                    refine hZero _ hh fun e he => ?_
                    have hCe : Finset.univ.filter (Communicates P e) ∈ E := by
                      rw [hE]; exact Finset.mem_image_of_mem _ (by simpa using he)
                    have := congrFun ha ⟨_, hCe⟩
                    simp only [L, LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.pi_apply,
                      LinearMap.sum_apply, LinearMap.proj_apply, Pi.zero_apply] at this
                    have hconst : ∀ j ∈ Finset.univ.filter (Communicates P e), a.1 j = a.1 e := by
                      intro j hj
                      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
                      exact (hClassConst _ hh e j he hj).symm
                    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul] at this
                    have hpos : (0:ℝ) < ((Finset.univ.filter (Communicates P e)).card : ℝ) := by
                      exact_mod_cast Finset.card_pos.2 ⟨e, by simp [Communicates, hRrefl]⟩
                    rcases mul_eq_zero.1 this with h | h
                    · exact absurd h hpos.ne'
                    · exact h
                  have := LinearMap.finrank_le_finrank_of_injective hinj
                  simpa [Module.finrank_fintype_fun_eq_card] using this
                -- lower bound
                have hlow : E.card ≤ Module.finrank ℝ H := by
                  let u : E → (S → ℝ) := fun C => Q *ᵥ (fun j => if j ∈ C.1 then 1 else 0)
                  have heval : ∀ (C : E) e, IsEssential P e → C.1 = Finset.univ.filter (Communicates P e) →
                      ∀ C' : E, u C' e = if C' = C then 1 else 0 := by
                    intro C e he hCe C'
                    simp only [u, Matrix.mulVec, dotProduct]
                    have hsupp : ∀ j, Q e j ≠ 0 → j ∈ C.1 := by
                      intro j hj
                      obtain ⟨m, hm⟩ := hQr e j hj
                      rw [hCe]; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                      exact ⟨⟨m, hm⟩, he j ⟨m, hm⟩⟩
                    split_ifs with hCC
                    · subst hCC
                      conv_rhs => rw [← hQ1 e]
                      refine Finset.sum_congr rfl fun j _ => ?_
                      by_cases hq : Q e j = 0
                      · simp [hq]
                      · rw [if_pos (hsupp j hq), mul_one]
                    · refine Finset.sum_eq_zero fun j _ => ?_
                      by_cases hq : Q e j = 0
                      · simp [hq]
                      · have hjC := hsupp j hq
                        have hjC' : j ∉ C'.1 := by
                          intro hjC'
                          obtain ⟨e', he', hC'e⟩ := hmemE C'.1 C'.2
                          apply hCC
                          apply Subtype.ext
                          rw [hC'e, ← hCe.symm.trans rfl]
                          rw [hCe] at hjC; rw [hC'e] at hjC'
                          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hjC hjC'
                          have hee' : Communicates P e' e := hCtrans _ _ _ hjC' (hCsymm _ _ hjC)
                          ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                          exact ⟨fun h => hCtrans _ _ _ (hCsymm _ _ hee') h, fun h => hCtrans _ _ _ hee' h⟩
                        simp [hjC']
                  have hli : LinearIndependent ℝ u := by
                    rw [Fintype.linearIndependent_iff]
                    intro g hg C
                    obtain ⟨e, he, hCe⟩ := hmemE C.1 C.2
                    have := congrFun hg e
                    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
                    simp only [heval C e he hCe, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
                      Finset.mem_univ, if_true] at this
                    exact this
                  have hle : Submodule.span ℝ (Set.range u) ≤ H := by
                    rw [Submodule.span_le]
                    rintro _ ⟨C, rfl⟩
                    exact (hmemH _).2 (by simp only [u]; rw [Matrix.mulVec_mulVec, hPQ])
                  have h1 := finrank_span_eq_card hli
                  have h2 := Submodule.finrank_mono hle
                  rw [h1, Fintype.card_coe] at h2
                  exact h2
                rw [hNC, Matrix.rank]
                omega
              · intro v w hw hQw hvC hvT
                have hQc : Q *ᵥ c = Q *ᵥ v := by
                  have := congrArg (Q *ᵥ ·) hw
                  simp only [Matrix.mulVec_mulVec, Matrix.mul_sub, Matrix.mul_one, hQP, sub_self,
                    Matrix.zero_mulVec, Matrix.mulVec_sub] at this
                  exact (sub_eq_zero.1 this.symm)
                have hv : v = Q *ᵥ c := by
                  funext s
                  by_cases hs : IsEssential P s
                  · rw [hQc]
                    simp only [Matrix.mulVec, dotProduct]
                    rw [← mul_one (v s), ← hQ1 s, Finset.mul_sum]
                    refine Finset.sum_congr rfl fun j _ => ?_
                    by_cases hq : Q s j = 0
                    · simp [hq]
                    · obtain ⟨m, hm⟩ := hQr s j hq
                      have hr : Reaches P s j := ⟨m, hm⟩
                      rw [hvC s j hs ⟨hr, hs j hr⟩, mul_comm]
                  · exact hvT s hs
                refine ⟨hv, ?_⟩
                have hA : (1 - P + Q) *ᵥ w = (1 - Q) *ᵥ c := by
                  rw [Matrix.add_mulVec, hw, hQw, add_zero, hv, Matrix.sub_mulVec, Matrix.one_mulVec]
                calc w = (Z * (1 - P + Q)) *ᵥ w := by rw [hZl, Matrix.one_mulVec]
                  _ = (Z * (1 - Q)) *ᵥ c := by rw [← Matrix.mulVec_mulVec, hA, Matrix.mulVec_mulVec]
            have hcost : ∀ x N, costN M f.toPolicy N x =
                ENNReal.ofReal (∑ t ∈ Finset.range N, ((sdMatrix M f) ^ t *ᵥ sdCost M f) x) := by
              intro x
              set P := sdMatrix M f with hPdef
              have hP0 : ∀ i j, 0 ≤ P i j := fun i j => ENNReal.toReal_nonneg
              have hPow0 : ∀ m : ℕ, ∀ i j, 0 ≤ (P ^ m) i j := by
                intro m
                induction m with
                | zero => intro i j; simp [Matrix.one_apply]; split_ifs <;> norm_num
                | succ m ih =>
                  intro i j
                  rw [pow_succ, Matrix.mul_apply]
                  exact Finset.sum_nonneg fun k _ => mul_nonneg (ih i k) (hP0 k j)
              have hPof : ∀ p : S × A, ∀ y, M.P p {y} = ENNReal.ofReal ((M.P p {y}).toReal) := fun p y =>
                (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
              haveI hinit : IsProbabilityMeasure (initMeasure f.toPolicy x) := by
                unfold initMeasure; exact Measure.isProbabilityMeasure_map measurable_prodMk_left.aemeasurable
              have hmarg : ∀ t : ℕ, ∀ g : S × A → ℝ≥0∞, Measurable g →
                  ∫⁻ ω, g (ω t) ∂(pathMeasure M f.toPolicy x) =
                    ∑ j, ENNReal.ofReal ((P ^ t) x j) * g (j, f.1 j) := by
                intro t
                induction t with
                | zero =>
                  intro g hg
                  have hg0 : Measurable fun ω : ℕ → S × A => g (ω 0) := hg.comp (measurable_pi_apply 0)
                  have hin : ∀ y : (Π _ : Finset.Iic 0, S × A), ∫⁻ ω : ℕ → S × A, g (ω 0) ∂(Kernel.traj (X := fun _ => S × A) (stepKernel M f.toPolicy) 0 y) =
                      g (y ⟨0, by simp⟩) := by
                    intro y
                    have h1 := Kernel.traj_map_frestrictLe_of_le (X := fun _ => S × A) (κ := stepKernel M f.toPolicy) (le_refl 0)
                    have hm : Measurable fun z : (Π i : Finset.Iic 0, S × A) => g (z ⟨0, by simp⟩) :=
                      hg.comp (measurable_pi_apply _)
                    have h2 : ∫⁻ ω : ℕ → S × A, g (ω 0) ∂(Kernel.traj (X := fun _ => S × A)
                          (stepKernel M f.toPolicy) 0 y) =
                        ∫⁻ z : (Π _ : Finset.Iic 0, S × A), g (z ⟨0, by simp⟩) ∂((Kernel.traj
                          (X := fun _ => S × A) (stepKernel M f.toPolicy) 0 y).map (Preorder.frestrictLe 0)) :=
                      by rw [lintegral_map hm (Preorder.measurable_frestrictLe 0)]; rfl
                    rw [h2]
                    rw [← Kernel.map_apply _ (Preorder.measurable_frestrictLe 0), h1,
                      Kernel.deterministic_apply, lintegral_dirac' _ hm]
                    rfl
                  unfold pathMeasure Kernel.trajMeasure
                  rw [Measure.lintegral_bind (Kernel.aemeasurable _) hg0.aemeasurable]
                  simp_rw [hin]
                  rw [lintegral_map (f := fun a : (Π _ : Finset.Iic 0, S × A) => g (a ⟨0, by simp⟩))
                    (hg.comp (measurable_pi_apply _)) (MeasurableEquiv.measurable _)]
                  have hμ0 : initMeasure f.toPolicy x = Measure.dirac (x, f.1 x) := by
                    unfold initMeasure
                    simp only [StationaryPolicy.toPolicy, Kernel.deterministic_apply]
                    ext s hs
                    rw [Measure.map_apply measurable_prodMk_left hs, Measure.dirac_apply' _ hs,
                      Measure.dirac_apply' _ (measurable_prodMk_left hs)]
                    rfl
                  have hm' : Measurable (fun a : S × A =>
                      g ((MeasurableEquiv.piUnique fun _ : Finset.Iic 0 => S × A).symm a ⟨0, by simp⟩)) :=
                    hg.comp ((measurable_pi_apply _).comp (MeasurableEquiv.measurable _))
                  rw [hμ0, lintegral_dirac' _ hm']
                  rw [pow_zero, Finset.sum_eq_single x (fun j _ hj => by simp [Matrix.one_apply, Ne.symm hj])
                    (by simp)]
                  simp
                | succ t ih =>
                  intro g hg
                  set κ := stepKernel M f.toPolicy with hκ
                  set μ := pathMeasure M f.toPolicy x with hμ
                  set G : S × A → ℝ≥0∞ := fun p => ∑ y, g (y, f.1 y) * M.P p {y} with hG
                  have hGm : Measurable G := Finset.measurable_sum _ fun y _ =>
                    measurable_const.mul (M.P.measurable_coe (measurableSet_singleton y))
                  have hinner : ∀ h, ∫⁻ z, g z ∂(κ t h) = G (lastPair t h) := by
                    intro h
                    haveI : IsMarkovKernel (M.P.comap (lastPair (S := S) (A := A) t) (measurable_pi_apply _)) :=
                      Kernel.IsMarkovKernel.comap _ _
                    haveI : IsMarkovKernel ((f.toPolicy.rule (t + 1)).comap
                        (fun p : (Π _ : Finset.Iic t, S × A) × S => (histFin t p.1, p.2))
                        (((measurable_histFin t).comp measurable_fst).prodMk measurable_snd)) :=
                      Kernel.IsMarkovKernel.comap _ _
                    rw [hκ, stepKernel, Kernel.lintegral_compProd _ _ _ hg]
                    simp only [Kernel.comap_apply, StationaryPolicy.toPolicy, Kernel.deterministic_apply]
                    rw [hG]
                    simp only []
                    rw [← lintegral_fintype]
                    refine lintegral_congr fun y => ?_
                    exact lintegral_dirac' _ (hg.comp measurable_prodMk_left)
                  have e1 : ∫⁻ ω, g (ω (t+1)) ∂μ = ∫⁻ ω, G (ω t) ∂μ := by
                    have hmap : ∫⁻ ω, g (ω (t+1)) ∂μ =
                        ∫⁻ p, g p.2 ∂(μ.map (fun ω => (Preorder.frestrictLe t ω, ω (t + 1)))) := by
                      exact (lintegral_map (hg.comp measurable_snd)
                        ((Preorder.measurable_frestrictLe t).prodMk (measurable_pi_apply _))).symm
                    rw [hmap, hμ, pathMeasure,
                      ← Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure,
                      Measure.lintegral_compProd (f := fun p => g p.2) (hg.comp measurable_snd)]
                    simp only []
                    rw [lintegral_map (Measurable.lintegral_kernel (κ := stepKernel M f.toPolicy t) hg)
                      (Preorder.measurable_frestrictLe t)]
                    refine lintegral_congr fun ω => ?_
                    rw [← hκ, hinner]; rfl
                  rw [e1, ih G hGm]
                  simp only [hG]
                  have hrhs : ∀ y, ENNReal.ofReal ((P ^ (t+1)) x y) =
                      ∑ j, ENNReal.ofReal ((P ^ t) x j) * M.P (j, f.1 j) {y} := by
                    intro y
                    rw [pow_succ, Matrix.mul_apply, ENNReal.ofReal_sum_of_nonneg
                      (fun j _ => mul_nonneg (hPow0 t x j) (hP0 j y))]
                    refine Finset.sum_congr rfl fun j _ => ?_
                    rw [ENNReal.ofReal_mul (hPow0 t x j), hPof (j, f.1 j) y]
                    rfl
                  simp_rw [hrhs, Finset.mul_sum, Finset.sum_mul]
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun j _ => ?_
                  ring
              intro N
              have hc0 : ∀ j, 0 ≤ sdCost M f j := fun j => M.c_nonneg j (f.1 j) (f.2.2 j)
              have hmeas : Measurable fun p : S × A => ENNReal.ofReal (M.c p) :=
                ENNReal.measurable_ofReal.comp M.c_meas
              unfold costN
              rw [show (∫⁻ ω, ∑ t ∈ Finset.range N, ENNReal.ofReal (M.c (ω t)) ∂pathMeasure M f.toPolicy x)
                  = ∑ t ∈ Finset.range N, ∫⁻ ω, ENNReal.ofReal (M.c (ω t)) ∂pathMeasure M f.toPolicy x from
                lintegral_finsetSum _ (fun t _ => hmeas.comp (measurable_pi_apply t))]
              rw [ENNReal.ofReal_sum_of_nonneg (f := fun t => (P ^ t *ᵥ sdCost M f) x) (fun t _ => by
                simp only [Matrix.mulVec, dotProduct]
                exact Finset.sum_nonneg fun j _ => mul_nonneg (hPow0 t x j) (hc0 j))]
              refine Finset.sum_congr rfl fun t _ => ?_
              rw [hmarg t _ hmeas]
              simp only [Matrix.mulVec, dotProduct]
              rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => mul_nonneg (hPow0 t x j) (hc0 j))]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [ENNReal.ofReal_mul (hPow0 t x j)]
              rfl
            have hP0 : ∀ i j, 0 ≤ sdMatrix M f i j := fun i j => ENNReal.toReal_nonneg
            have hP1 : ∀ i, ∑ j, sdMatrix M f i j = 1 := by
              intro i
              simp only [sdMatrix, Matrix.of_apply]
              rw [← ENNReal.toReal_sum (fun j _ => measure_ne_top _ _), sum_measure_singleton,
                Finset.coe_univ, measure_univ, ENNReal.toReal_one]
            obtain ⟨htend, hQP, hPQ, hQQ, hQ0, hQ1, hQr⟩ := keyA (sdMatrix M f) hP0 hP1
            have hc0 : ∀ i, 0 ≤ sdCost M f i := fun i => M.c_nonneg i _ (f.2.2 i)
            have hJ0 : ∀ i, 0 ≤ (limitMatrix (sdMatrix M f) *ᵥ sdCost M f) i := fun i =>
              Finset.sum_nonneg fun j _ => mul_nonneg (hQ0 i j) (hc0 j)
            have havg : ∀ i, avgCost M f.toPolicy i =
                ENNReal.ofReal ((limitMatrix (sdMatrix M f) *ᵥ sdCost M f) i) := by
              intro x
              unfold avgCost
              apply Tendsto.limsup_eq
              rw [← tendsto_add_atTop_iff_nat 1]
              have hm : Tendsto (fun N => (cesaroMean (sdMatrix M f) N *ᵥ sdCost M f) x) atTop
                  (𝓝 ((limitMatrix (sdMatrix M f) *ᵥ sdCost M f) x)) :=
                (((Continuous.matrix_mulVec continuous_id continuous_const).tendsto _).comp htend).apply_nhds x
              refine (ENNReal.tendsto_ofReal hm).congr fun N => ?_
              rw [hcost, cesaroMean, Matrix.smul_mulVec, Matrix.sum_mulVec, Pi.smul_apply, smul_eq_mul,
                Finset.sum_apply]
              rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos (by positivity)]
              congr 2
              rw [ENNReal.ofReal_add (by positivity) zero_le_one]; simp
            have hJr : (fun i => (avgCost M f.toPolicy i).toReal) =
                limitMatrix (sdMatrix M f) *ᵥ sdCost M f := by
              funext i; rw [havg, ENNReal.toReal_ofReal (hJ0 i)]
            obtain ⟨hU, hrank, h3a, h3b, hcl, huniq⟩ := keyB (sdMatrix M f) _ hP0 hP1 htend hQP hPQ hQQ
              hQ1 hQr (sdCost M f)
            refine ⟨htend, hU, havg, hrank, ?_, h3b, ?_, ?_⟩
            · rw [hJr]; exact h3a
            · intro s s' hs hss'; rw [havg, havg, hcl s s' hs hss']
            · intro v w hw hQw hvC hvT
              have hJr' : ∀ i, (avgCost M f.toPolicy i).toReal =
                  (limitMatrix (sdMatrix M f) *ᵥ sdCost M f) i := fun i => congrFun hJr i
              simp only [hJr'] at hvT
              rw [hJr]
              exact huniq v w hw hQw hvC hvT
