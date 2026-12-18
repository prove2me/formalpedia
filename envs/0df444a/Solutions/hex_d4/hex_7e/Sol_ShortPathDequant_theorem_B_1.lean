-- Prove2me | solution 1 for ShortPathDequant.theorem_B_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:56:25.413037+00:00
-- url     : https://prove2.me/submissions/c53555b0-b135-45ba-86a4-7dac85cb3ce0

import Mathlib
import Definitions.hex_dc.hex_01.Def_ShortPathDequant_Basic
import Definitions.hex_c5.hex_0b.Def_ShortPathDequant_Framework

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

open ShortPathDequant
/-- **Theorem B.1** (Generic ranking-based reduction; corrected: the running-time clause assumes
every search region, not only those of points of `S`, has size at most `M`), arXiv:2604.12131v1,
p. 34 (PDF 36).

`Ω` is the finite type `α`, `H : α → ℝ`, `S ⊆ T ⊆ α`, and `s, t, M, τ` are parameters with
1. `S ⊆ {x : H(x) ≤ τ} ⊆ T`;
2. for every `x ∈ S` the region `N(x)` contains an optimum point of `H`;
3. `|S| ≥ s > 0` and `|T| ≤ t`.
For `δ ∈ (0, 1/2)`, `N = ⌈(|Ω|/s) ln(2/δ)⌉` and `K = min{N, ⌈(2/δ) N t/|Ω|⌉}`, the algorithm that
samples `N` independent uniform points of `Ω`, retains `K` sampled points of smallest `H`-value
(any tie-breaking), searches the region of each retained point and outputs a point of minimum
`H`-value among all examined points outputs an optimum point with probability at least `1 − δ`
(under hypotheses 1–3 as printed). If moreover every region has size at most `M`, its running
time is at most `N + K M` steps on every run (`N` evaluations of `H`, `K M` examined points). -/
theorem solution {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (H : α → ℝ) (S T : Finset α) (s t M τ : ℝ) (region : α → Finset α)
    (h1S : ∀ x ∈ S, H x ≤ τ) (h1T : ∀ x, H x ≤ τ → x ∈ T)
    (h2 : ∀ x ∈ S, ∃ y ∈ region x, ∀ x', H y ≤ H x')
    (hs0 : 0 < s) (hs : s ≤ S.card) (ht : (T.card : ℝ) ≤ t)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : ℕ → Ω → α) (hZ : IsUniformSource P Z) :
    let N : ℕ := ⌈((Fintype.card α : ℝ) / s) * Real.log (2 / δ)⌉₊
    let K : ℕ := min N ⌈(2 / δ) * N * t / (Fintype.card α : ℝ)⌉₊
    1 - δ ≤ P.real {ω | ∀ R : Finset ℕ, IsKSmallest H (fun j => Z j ω) N K R →
        rankOutputsOptimum H (fun j => Z j ω) N region R} ∧
      ((∀ x, ((region x).card : ℝ) ≤ M) → ∀ (z : ℕ → α) (R : Finset ℕ), IsKSmallest H z N K R →
        (rankCost z N region R : ℝ) ≤ N + K * M) := by
  classical
  intro N K
  obtain ⟨hZm, hZind, hZlaw⟩ := hZ
  have hall : ∀ s : Set α, MeasurableSet s := fun s => s.toFinite.measurableSet
  refine ⟨?_, ?_⟩
  swap
  · -- the cost bound
    intro hM z R hR
    obtain ⟨_, hRcard, _⟩ := hR
    unfold rankCost
    push_cast
    have h1 : ∑ i ∈ R, ((region (z i)).card : ℝ) ≤ ∑ _i ∈ R, M :=
      Finset.sum_le_sum fun i _ => hM _
    rw [Finset.sum_const, hRcard, nsmul_eq_mul] at h1
    linarith
  -- the probability bound
  have hSpos : (0 : ℝ) < S.card := lt_of_lt_of_le hs0 hs
  have hSne : S.Nonempty := by
    rw [← Finset.card_pos]
    exact_mod_cast hSpos
  haveI : Nonempty α := ⟨hSne.choose⟩
  have hαpos : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  have hlaw : ∀ j (E : Finset α), P.real (Z j ⁻¹' ↑E) = E.card / Fintype.card α := by
    intro j E
    rw [measureReal_def, ← Measure.map_apply (hZm j) (hall _), hZlaw j, uniformOn_univ,
      Measure.count_apply_finset, ENNReal.toReal_div]
    simp
  set A : Set Ω := {ω | ∃ j ∈ Finset.range N, Z j ω ∈ S} with hA
  set B : Set Ω := {ω | ((Finset.range N).filter fun j => Z j ω ∈ T).card ≤ K} with hB
  -- on `A ∩ B` the ranking algorithm outputs an optimum
  have hsub : A ∩ B ⊆ {ω | ∀ R : Finset ℕ, IsKSmallest H (fun j => Z j ω) N K R →
      rankOutputsOptimum H (fun j => Z j ω) N region R} := by
    rintro ω ⟨⟨j, hjN, hjS⟩, hBω⟩ R hR
    obtain ⟨hRN, hRcard, hRmin⟩ := hR
    have hjR : j ∈ R := by
      by_contra hjR
      have hsubT : insert j R ⊆ (Finset.range N).filter fun i => Z i ω ∈ T := by
        intro i hi
        rw [Finset.mem_insert] at hi
        rw [Finset.mem_filter]
        rcases hi with rfl | hi
        · exact ⟨hjN, h1T _ (h1S _ hjS)⟩
        · exact ⟨hRN hi, h1T _ ((hRmin i hi j hjN hjR).trans (h1S _ hjS))⟩
      have hc := Finset.card_le_card hsubT
      rw [Finset.card_insert_of_notMem hjR, hRcard] at hc
      have hc2 : K + 1 ≤ K := hc.trans hBω
      omega
    obtain ⟨y, hy, hymin⟩ := h2 _ hjS
    have hyE : y ∈ rankExamined (fun j => Z j ω) N region R := by
      unfold rankExamined
      rw [Finset.mem_union, Finset.mem_biUnion]
      exact Or.inr ⟨j, hjR, hy⟩
    intro y0 _ hy0min x
    exact (hy0min y hyE).trans (hymin x)
  -- `P(Aᶜ) ≤ δ/2`: some sample lands in `S`
  have hAc : P.real Aᶜ ≤ δ / 2 := by
    have hAc_eq : Aᶜ = ⋂ j ∈ Finset.range N, Z j ⁻¹' (↑S : Set α)ᶜ := by
      ext ω
      simp [hA]
    rw [hAc_eq, measureReal_def, hZind.meas_biInter (S := Finset.range N)
      (fun j _ => ⟨_, hall _, rfl⟩), ENNReal.toReal_prod]
    have hfac : ∀ j ∈ Finset.range N, (P (Z j ⁻¹' (↑S : Set α)ᶜ)).toReal
        = 1 - S.card / Fintype.card α := by
      intro j _
      rw [← measureReal_def, Set.preimage_compl, probReal_compl_eq_one_sub ((hZm j) (hall _)),
        hlaw]
    rw [Finset.prod_congr rfl hfac, Finset.prod_const, Finset.card_range]
    set x : ℝ := (S.card : ℝ) / Fintype.card α with hx
    have hx1 : x ≤ 1 := by
      rw [hx, div_le_one hαpos]
      exact_mod_cast Finset.card_le_univ S
    have hN : (Fintype.card α : ℝ) / s * Real.log (2 / δ) ≤ N := Nat.le_ceil _
    have hlog : 0 ≤ Real.log (2 / δ) :=
      Real.log_nonneg (by rw [le_div_iff₀ hδ0]; linarith)
    have hNx : Real.log (2 / δ) ≤ N * x := by
      have h1 : (Fintype.card α : ℝ) / s * Real.log (2 / δ) * (s / Fintype.card α)
          = Real.log (2 / δ) := by
        field_simp
      have hsα : s / Fintype.card α ≤ x := by
        rw [hx]
        gcongr
      calc Real.log (2 / δ)
          = (Fintype.card α : ℝ) / s * Real.log (2 / δ) * (s / Fintype.card α) := h1.symm
        _ ≤ N * (s / Fintype.card α) := by gcongr
        _ ≤ N * x := by gcongr
    calc (1 - x) ^ N ≤ (Real.exp (-x)) ^ N :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-x)]) N
      _ = Real.exp (-(N * x)) := by
          rw [← Real.exp_nat_mul]
          congr 1
          ring
      _ ≤ Real.exp (-Real.log (2 / δ)) := Real.exp_le_exp.mpr (by linarith)
      _ = δ / 2 := by
          rw [Real.exp_neg, Real.exp_log (by positivity)]
          field_simp
  -- `P(Bᶜ) ≤ δ/2`: few samples land in `T` (Markov)
  have hBc : P.real Bᶜ ≤ δ / 2 := by
    by_cases hKN : K = N
    · have hBe : Bᶜ = ∅ := by
        ext ω
        simp only [hB, Set.mem_compl_iff, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false,
          not_not]
        calc _ ≤ (Finset.range N).card := Finset.card_filter_le _ _
          _ = K := by rw [Finset.card_range, hKN]
      rw [hBe, measureReal_empty]
      linarith
    · have hKeq : K = ⌈(2 / δ) * N * t / (Fintype.card α : ℝ)⌉₊ := by
        have : K = min N ⌈(2 / δ) * N * t / (Fintype.card α : ℝ)⌉₊ := rfl
        omega
      have hKge : (2 / δ) * N * t / (Fintype.card α : ℝ) ≤ K := by
        rw [hKeq]
        exact Nat.le_ceil _
      set X : Ω → ℝ := fun ω => ∑ j ∈ Finset.range N,
        (↑T : Set α).indicator (fun _ => (1 : ℝ)) (Z j ω) with hX
      have hXcard : ∀ ω, X ω = ((Finset.range N).filter fun j => Z j ω ∈ T).card := by
        intro ω
        simp only [hX, Set.indicator_apply, Finset.mem_coe]
        rw [Finset.card_filter]
        push_cast
        rfl
      have hsubB : Bᶜ ⊆ {ω | ((K : ℝ) + 1) ≤ X ω} := by
        intro ω hω
        simp only [hB, Set.mem_compl_iff, Set.mem_setOf_eq, not_le] at hω
        simp only [Set.mem_setOf_eq, hXcard]
        exact_mod_cast hω
      have hint : ∀ j, Integrable (fun ω => (↑T : Set α).indicator (fun _ => (1 : ℝ)) (Z j ω)) P := by
        intro j
        have e : (fun ω => (↑T : Set α).indicator (fun _ => (1 : ℝ)) (Z j ω))
            = (Z j ⁻¹' ↑T).indicator (fun _ => (1 : ℝ)) := by
          funext ω
          simp [Set.indicator_apply]
        rw [e]
        exact (integrable_const (1 : ℝ)).indicator ((hZm j) (hall _))
      have hXint : Integrable X P := integrable_finsetSum _ fun j _ => hint j
      have hXnn : 0 ≤ᵐ[P] X := ae_of_all _ fun ω =>
        Finset.sum_nonneg fun j _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _
      have hmarkov := mul_meas_ge_le_integral_of_nonneg hXnn hXint ((K : ℝ) + 1)
      have hEX : ∫ ω, X ω ∂P = N * (T.card / Fintype.card α) := by
        simp only [hX]
        rw [integral_finsetSum _ fun j _ => hint j]
        have hj : ∀ j ∈ Finset.range N,
            ∫ ω, (↑T : Set α).indicator (fun _ => (1 : ℝ)) (Z j ω) ∂P
              = T.card / Fintype.card α := by
          intro j _
          have e : (fun ω => (↑T : Set α).indicator (fun _ => (1 : ℝ)) (Z j ω))
              = (Z j ⁻¹' ↑T).indicator 1 := by
            funext ω
            simp [Set.indicator_apply]
          rw [e, integral_indicator_one ((hZm j) (hall _)), hlaw]
        rw [Finset.sum_congr rfl hj, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [hEX] at hmarkov
      have hK1 : (0 : ℝ) < (K : ℝ) + 1 := by positivity
      have hNT : (N : ℝ) * (T.card / Fintype.card α) ≤ δ / 2 * ((K : ℝ) + 1) := by
        have h1 : (N : ℝ) * (T.card / Fintype.card α) ≤ (N : ℝ) * (t / Fintype.card α) := by
          gcongr
        have h2 : (N : ℝ) * (t / Fintype.card α) = δ / 2 * ((2 / δ) * N * t / Fintype.card α) := by
          field_simp
        have h3 : δ / 2 * ((2 / δ) * N * t / Fintype.card α) ≤ δ / 2 * (K : ℝ) := by
          gcongr
        nlinarith
      calc P.real Bᶜ ≤ P.real {ω | ((K : ℝ) + 1) ≤ X ω} := measureReal_mono hsubB
        _ ≤ δ / 2 := by
            by_contra hcon
            push_neg at hcon
            have : δ / 2 * ((K : ℝ) + 1) < ((K : ℝ) + 1) * P.real {ω | ((K : ℝ) + 1) ≤ X ω} := by
              nlinarith
            linarith
  -- combine
  have hfinal : 1 - δ ≤ P.real (A ∩ B) := by
    have h1 : P.real (A ∩ B ∪ (A ∩ B)ᶜ) ≤ P.real (A ∩ B) + P.real (A ∩ B)ᶜ :=
      measureReal_union_le _ _
    rw [Set.union_compl_self, probReal_univ] at h1
    have h2 : P.real (A ∩ B)ᶜ ≤ P.real Aᶜ + P.real Bᶜ := by
      rw [Set.compl_inter]
      exact measureReal_union_le _ _
    linarith
  exact hfinal.trans (measureReal_mono hsub)
