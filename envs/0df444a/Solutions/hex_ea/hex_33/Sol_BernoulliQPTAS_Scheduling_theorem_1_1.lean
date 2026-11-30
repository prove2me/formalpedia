-- Prove2me | solution 1 for BernoulliQPTAS.Scheduling.theorem_1_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T14:27:56.02206+00:00
-- url     : https://prove2.me/submissions/ed32009f-2e8e-41d4-b2c7-53d9ae5bf0dc

import Definitions.hex_bb.hex_d3.Def_BQP_P
import Definitions.hex_2a.hex_2c.Def_BQP_F
import Definitions.hex_22.hex_65.Def_BQP_G
import Definitions.hex_a3.hex_a0.Def_BQP_C
import Definitions.hex_0f.hex_63.Def_BQP_J
import Definitions.hex_2e.hex_74.Def_BQP_K

open scoped NNReal ENNReal BigOperators
set_option autoImplicit false

namespace BernoulliQPTAS.Scheduling
namespace QP

variable {N m : ℕ}

theorem one_le_ceil_inv (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1) : 1 ≤ ⌈1 / η⌉₊ := by
  have : (1 : ℝ) ≤ 1 / η := by rw [le_div_iff₀ hη]; linarith
  exact Nat.one_le_iff_ne_zero.mpr (by
    intro h; rw [Nat.ceil_eq_zero] at h; linarith)

theorem inv_ceil_le (η : ℝ) (hη : 0 < η) : 1 / (⌈1 / η⌉₊ : ℝ) ≤ η := by
  have h1 : 1 / η ≤ (⌈1 / η⌉₊ : ℝ) := Nat.le_ceil _
  have hpos : 0 < 1 / η := by positivity
  rw [div_le_iff₀ (lt_of_lt_of_le hpos h1)]
  calc (1 : ℝ) = η * (1 / η) := by field_simp
    _ ≤ η * ⌈1 / η⌉₊ := by gcongr

/-- The arithmetic of the final ratio. -/
theorem ratio_arith (A Bq Mm X Y P Vdp rcv ε c γ η NPq D2 : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ Bq) (hP : P = A + Bq + Mm) (hXY : X + (A + Bq) ≤ Y) (hPY : P ≤ Y)
    (hMX : Mm ≤ X) (hM0 : 0 ≤ Mm) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hc : c = 1 + ε) (hγ : γ = 1 + ε) (hVdp : Vdp ≤ γ * c * X)
    (hNP : NPq ≤ ε * P) (hD2 : D2 ≤ ε * P)
    (hrc : rcv ≤ A + NPq + max (Vdp + D2 + Bq) (Bq + Mm)) (h5 : 5 * ε ≤ η) :
    rcv ≤ (1 + η) * Y := by
  have hX0 : 0 ≤ X := le_trans hM0 hMX
  have hgc : 1 ≤ γ * c := by rw [hγ, hc]; nlinarith
  have hmax : max (Vdp + D2 + Bq) (Bq + Mm) ≤ γ * c * X + ε * P + Bq := by
    apply max_le
    · linarith
    · nlinarith
  have hY0 : 0 ≤ Y := by linarith
  have h1 : rcv ≤ A + Bq + 2 * ε * P + γ * c * X := by linarith
  have h2 : A + Bq + γ * c * X ≤ γ * c * Y := by nlinarith
  have h3 : γ * c + 2 * ε ≤ 1 + η := by rw [hγ, hc]; nlinarith
  have h4 : 2 * ε * P ≤ 2 * ε * Y := by nlinarith
  nlinarith

/-- Correctness for `2 ≤ m`. -/
theorem correct_red [NeZero m] (hm : 2 ≤ m) (I : Instance N m) (hN : 1 ≤ N) (η : ℝ) (hη : 0 < η)
    (hη1 : η ≤ 1) :
    ∃ t, LookupPolicy (qptasProgram I ⌈1 / η⌉₊).val (N + 1) (qptasProgram I ⌈1 / η⌉₊).val.root
        (fun _ => 0) t ∧ Admissible I (initialState Finset.univ) t ∧
      rc I t ≤ (1 + η) * V I (fun _ => 0) Finset.univ := by
  set k := ⌈1 / η⌉₊ with hkdef
  have hk : 1 ≤ k := one_le_ceil_inv η hη hη1
  have hm1 : m ≠ 1 := by omega
  obtain ⟨hv1, hRT⟩ := reduction_val I k hN hk
  set r := (reductionProgram I k).run (emptyTable N) with hr
  have hout : (qptasProgram I k).val = ⟨r.val.2, r.val.1.1, 5 * k, r.val.1.2⟩ := by
    simp only [qptasProgram, hm1, if_false]; rfl
  rw [hout]
  set out : Compiled N := ⟨r.val.2, r.val.1.1, 5 * k, r.val.1.2⟩ with hodef
  have hroot : out.root = rootR I k := by simp [hodef, hv1]
  have hoff : out.offset = DQ I k := by simp [hodef, hv1]
  set I' := roundedInst I k with hI'
  set classes := classesL I k
  have hc : ClassesOK I' classes := classes_ok I k hN hk
  set Vdp : ℝ := (VQ I.probability (5 * k) classes (counts0 I k).sum (sortL (fun _ : Fin m => (0 : ℚ)))
    (counts0 I k) : ℝ) with hVdp
  have hrel0 : sortL (fun _ : Fin m => (0 : ℚ)) = rel0 (m := m) := sortL_const 0
  have hdp : ∀ fuel, (mediumL I k).length ≤ fuel → ∃ t,
      LookupPolicy out fuel (dpRoot I k) (fun _ => DQ I k) t ∧
      (∀ s : State N m, s.remaining = (mediumL I k).toFinset → (∀ i, (s.free i : ℝ) ≤ DQ I k) →
        (s.now : ℝ) ≤ DQ I k → Admissible I s t) ∧
      rc I t ≤ (mediumL I k).length * (DQ I k : ℝ) + Vdp := by
    intro fuel hfuel
    have hent : (counts0 I k).all (· == 0) = true ∨
        out.table (.dp (sortL (fun _ : Fin m => (0 : ℚ))) (counts0 I k)) ≠ none := by
      rw [hrel0]; exact hRT.root
    obtain ⟨t, h1, h2, h3⟩ := dp_tree I I' (5 * k) (by omega) classes hc
      (roundedInst_size_ge I k) rfl out rfl (DQ I k) (DQ_nonneg I k) hoff hRT.dpok hRT.dpclosed
      (counts0 I k) (fun _ => 0) (counts0_ok I k) (fun _ => le_refl _) hent fuel
      (by rw [counts0_sum]; exact hfuel)
    refine ⟨t, ?_, ?_, ?_⟩
    · rw [hrel0] at h1; simpa [dpRoot] using h1
    · intro s hs hfree hnow
      apply h2 s (by rw [hs, jobsOf_counts0]) (by simpa using hfree)
      have : qmin (fun _ : Fin m => (0 : ℚ)) = 0 := rfl
      simpa [this] using hnow
    · have e : ((counts0 I k).sum : ℝ) = ((mediumL I k).length : ℝ) := by
        exact_mod_cast counts0_sum I k
      rw [e] at h3; exact h3
  obtain ⟨t, ht1, ht2, ht3⟩ := reduction_tree hm I k hN hk out hroot hRT Vdp hdp
  refine ⟨t, ht1, ht2, ?_⟩
  -- the bounds
  set ε : ℝ := 1 / (5 * (k : ℝ)) with hε
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hε0 : 0 ≤ ε := by positivity
  have hε1 : ε ≤ 1 := by rw [hε, div_le_one (by positivity)]; linarith
  have h5 : 5 * ε ≤ η := by
    have := inv_ceil_le η hη
    rw [hε]; rw [← hkdef] at this
    calc 5 * (1 / (5 * (k : ℝ))) = 1 / (k : ℝ) := by field_simp
      _ ≤ η := this
  set M := (mediumL I k).toFinset
  set L := (largeL I k).toFinset
  set Q := (smallL I k).toFinset
  have hγ : (1 + 1 / ((5 * k : ℕ) : ℝ)) = 1 + ε := by rw [hε]; push_cast; ring
  -- Lemma 4.2
  have hV1 : Vdp ≤ Pm I' M + (1 + ε) * (Vord I' (fun _ => 0) M - Pm I' M) := by
    have := VQ_le I' (5 * k) (by omega) classes hc (counts0 I k) (fun _ => 0) (fun _ => 0)
      (counts0_ok I k) (PermLE.of_le (fun i => by simp))
    rw [jobsOf_counts0, hγ] at this
    exact this
  have hV2 : Vord I' (fun _ => 0) M ≤ V I' (fun _ => 0) M := Vord_le_V I' _ M
  have hV3 : V I' (fun _ => 0) M ≤ (1 + ε) * V I (fun _ => 0) M := by
    have := V_stretch I I' (1 + ε) (by linarith) M (fun j _ => rfl) (by
      intro j hj
      have hj' : j ∈ mediumL I k := List.mem_toFinset.mp hj
      rw [roundedInst_size_medium I k hN hk j hj']
      have h := rsz_lt I k hN hk j hj'
      have hb : ((baseQ k : ℚ) : ℝ) = 1 + ε := by
        simp only [baseQ]; push_cast; rw [epsQ_cast k hk]
      have : ((rsz I k j : ℚ) : ℝ) < ((baseQ k * I.size j : ℚ) : ℝ) := by exact_mod_cast h
      rw [Rat.cast_mul, hb] at this
      exact this.le) (fun _ => 0)
    simpa using this
  have hPI' : 0 ≤ Pm I' M := Finset.sum_nonneg (fun j _ => by
    simp only [mu, pr, sz]
    exact mul_nonneg (by exact_mod_cast (I'.probability_pos j).le)
      (by exact_mod_cast (I'.size_pos j).le))
  have hPnn : ∀ U : Finset (Fin N), 0 ≤ Pm I U := fun U => Finset.sum_nonneg (fun j _ => by
    simp only [mu, pr, sz]
    exact mul_nonneg (by exact_mod_cast (I.probability_pos j).le)
      (by exact_mod_cast (I.size_pos j).le))
  have hVord0 : Pm I' M ≤ Vord I' (fun _ => 0) M ∨ True := Or.inr trivial
  have hVdp : Vdp ≤ (1 + ε) * (1 + ε) * V I (fun _ => 0) M := by
    have h1 : Vdp ≤ (1 + ε) * Vord I' (fun _ => 0) M := by nlinarith
    nlinarith
  -- Lemma 2.2
  have hsub : (Finset.univ : Finset (Fin N)) \ M = L ∪ Q := by
    ext j
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union, M, L, Q,
      List.mem_toFinset, mem_largeL, mem_smallL, mem_mediumL]
    constructor
    · intro h
      by_cases hT : TQ I k ≤ I.size j
      · exact Or.inl hT
      · right; push Not at hT h; exact ⟨hT, h hT⟩
    · rintro (h | h)
      · intro h'; linarith [h'.1]
      · intro h'; linarith [h'.2, h.2]
  have hLQ : Disjoint L Q := by
    rw [Finset.disjoint_left]; intro j hjL hjQ
    simp only [L, Q, List.mem_toFinset, mem_largeL, mem_smallL] at hjL hjQ
    linarith [hjQ.1]
  have hMLQ : Disjoint M (L ∪ Q) := by
    rw [← hsub]; exact Finset.disjoint_sdiff
  have hPsplit : Pm I Finset.univ = Pm I L + Pm I Q + Pm I M := by
    have : (Finset.univ : Finset (Fin N)) = M ∪ (L ∪ Q) := by
      rw [← hsub, Finset.union_sdiff_of_subset (Finset.subset_univ _)]
    rw [this, Pm, Finset.sum_union hMLQ, Finset.sum_union hLQ]; simp only [Pm]; ring
  have hXY : V I (fun _ => 0) M + (Pm I L + Pm I Q) ≤ V I (fun _ => 0) Finset.univ := by
    have := V_add_le I (fun _ => 0) (fun _ => le_refl _) (Finset.subset_univ M)
    rw [hsub, Pm, Finset.sum_union hLQ] at this
    simpa [Pm] using this
  have hPY : Pm I Finset.univ ≤ V I (fun _ => 0) Finset.univ := by
    have := V_add_le I (fun _ => 0) (fun _ => le_refl _) (Finset.empty_subset Finset.univ)
    rw [V_empty, Finset.sdiff_empty] at this; linarith
  have hMX : Pm I M ≤ V I (fun _ => 0) M := by
    have := V_add_le I (fun _ => 0) (fun _ => le_refl _) (Finset.empty_subset M)
    rw [V_empty, Finset.sdiff_empty] at this; linarith
  -- Theorem 3.1 estimates
  have hPpos : (0 : ℝ) < Pm I Finset.univ := by
    rw [← Pq_cast]; exact_mod_cast Pq_pos I hN
  have hTpos : (0 : ℝ) < (TQ I k : ℝ) := by exact_mod_cast TQ_pos I k hN hk
  have hTe : (TQ I k : ℝ) * ε = N * Pm I Finset.univ := by
    have := TQ_mul I k hk
    rw [hε, ← epsQ_cast k hk, ← Pq_cast]; exact_mod_cast this
  have hNP : (N : ℝ) * Pm I Finset.univ * ∑ j ∈ L, pr I j ≤ ε * Pm I Finset.univ := by
    have hsum : ∑ j ∈ L, pr I j ≤ Pm I Finset.univ / (TQ I k : ℝ) := by
      rw [le_div_iff₀ hTpos, Finset.sum_mul]
      calc ∑ j ∈ L, pr I j * (TQ I k : ℝ) ≤ ∑ j ∈ L, mu I j := by
            apply Finset.sum_le_sum; intro j hj
            have hjL : TQ I k ≤ I.size j := (mem_largeL I k j).mp (List.mem_toFinset.mp hj)
            simp only [mu, sz]
            apply mul_le_mul_of_nonneg_left (by exact_mod_cast hjL)
            simp only [pr]; exact_mod_cast (I.probability_pos j).le
        _ ≤ Pm I Finset.univ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun j _ _ => by
              simp only [mu, pr, sz]
              exact mul_nonneg (by exact_mod_cast (I.probability_pos j).le)
                (by exact_mod_cast (I.size_pos j).le))
    have hNn : (0 : ℝ) ≤ N * Pm I Finset.univ := by positivity
    calc (N : ℝ) * Pm I Finset.univ * ∑ j ∈ L, pr I j
        ≤ N * Pm I Finset.univ * (Pm I Finset.univ / (TQ I k : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum hNn
      _ = ε * Pm I Finset.univ := by
          field_simp
          nlinarith [hTe]
  have hD2 : ((((smallL I k).length + (mediumL I k).length : ℕ) : ℝ)) * (DQ I k : ℝ) ≤
      ε * Pm I Finset.univ := by
    have hlen : (smallL I k).length + (mediumL I k).length ≤ N := by
      have := listL_length I k; simp only [listL, List.length_append] at this; omega
    have hD : (DQ I k : ℝ) * N = ε * Pm I Finset.univ := by
      rw [hε, ← epsQ_cast k hk, ← Pq_cast]; exact_mod_cast DQ_mul I k hN
    have hD0 : (0 : ℝ) ≤ DQ I k := by exact_mod_cast DQ_nonneg I k
    calc ((((smallL I k).length + (mediumL I k).length : ℕ) : ℝ)) * (DQ I k : ℝ)
        ≤ (N : ℝ) * DQ I k := by gcongr
      _ = ε * Pm I Finset.univ := by linarith
  exact ratio_arith (Pm I L) (Pm I Q) (Pm I M) (V I (fun _ => 0) M) (V I (fun _ => 0) Finset.univ)
    (Pm I Finset.univ) Vdp (rc I t) ε (1 + ε) (1 + ε) η _ _ (hPnn L) (hPnn Q) hPsplit hXY hPY
    hMX (hPnn M) hε0 hε1 rfl rfl (by linarith [hVdp]) hNP hD2 ht3 h5

/-- Correctness for `m = 1`. -/
theorem correct_sept (I : Instance N 1) (η : ℝ) :
    ∃ t, LookupPolicy (qptasProgram I ⌈1 / η⌉₊).val (N + 1) (qptasProgram I ⌈1 / η⌉₊).val.root
        (fun _ => 0) t ∧ Admissible I (initialState Finset.univ) t ∧
      rc I t ≤ V I (fun _ => 0) Finset.univ := by
  obtain ⟨h1, h2, h3⟩ := sept_val I
  set r := (septProgram I).run (emptyTable N)
  have hout : (qptasProgram I ⌈1 / η⌉₊).val = ⟨r.val.2, r.val.1, 1, 0⟩ := by
    simp only [qptasProgram, if_true]; rfl
  rw [hout]
  exact sept_tree I _ (by simp [h1]) h2 h3

theorem relv_initial [NeZero m] : relv (initialState Finset.univ : State N m) = fun _ => 0 := by
  funext i; simp [relv, initialState]

/-- Lower bound on the optimum. -/
theorem V_le_optimum [NeZero m] (I : Instance N m) :
    ENNReal.ofReal (V I (fun _ => 0) Finset.univ) ≤ optimum I (initialState Finset.univ) := by
  apply le_optimum
  intro t ht
  rw [treeCost_eq_ofReal I _ t ht]
  apply ENNReal.ofReal_le_ofReal
  have := V_le_rc I _ t ht
  rwa [relv_initial] at this

theorem correct (I : Instance N m) (hm : 0 < m) (hmN : m < N) (η : ℝ) (hη : 0 < η)
    (hη1 : η ≤ 1) :
    ∃ t : PolicyTree N m,
      LookupPolicy (qptasProgram I ⌈1 / η⌉₊).val (N + 1) (qptasProgram I ⌈1 / η⌉₊).val.root
        (fun _ => 0) t ∧
      Admissible I (initialState Finset.univ) t ∧
      treeCost I t ≤ ENNReal.ofReal (1 + η) * optimum I (initialState Finset.univ) := by
  have : NeZero m := ⟨by omega⟩
  have key : ∃ t : PolicyTree N m,
      LookupPolicy (qptasProgram I ⌈1 / η⌉₊).val (N + 1) (qptasProgram I ⌈1 / η⌉₊).val.root
        (fun _ => 0) t ∧ Admissible I (initialState Finset.univ) t ∧
      rc I t ≤ (1 + η) * V I (fun _ => 0) Finset.univ := by
    by_cases h1 : m = 1
    · subst h1
      obtain ⟨t, ht1, ht2, ht3⟩ := correct_sept I η
      refine ⟨t, ht1, ht2, ?_⟩
      have h0 : 0 ≤ V I (fun _ => 0) Finset.univ := le_trans (rc_nonneg I t) ht3
      nlinarith
    · exact correct_red (by omega) I (by omega) η hη hη1
  obtain ⟨t, ht1, ht2, ht3⟩ := key
  refine ⟨t, ht1, ht2, ?_⟩
  rw [treeCost_eq_ofReal I _ t ht2]
  calc ENNReal.ofReal (rc I t) ≤ ENNReal.ofReal ((1 + η) * V I (fun _ => 0) Finset.univ) :=
        ENNReal.ofReal_le_ofReal ht3
    _ = ENNReal.ofReal (1 + η) * ENNReal.ofReal (V I (fun _ => 0) Finset.univ) :=
        ENNReal.ofReal_mul (by linarith)
    _ ≤ ENNReal.ofReal (1 + η) * optimum I (initialState Finset.univ) := by
        gcongr; exact V_le_optimum I

/-- The runtime bound. -/
theorem runtime : ∃ (C a : ℝ) (b : ℕ), 0 < C ∧ 0 < a ∧
    ∀ {N m : ℕ} (I : Instance N m), 0 < m → m < N → ∀ η : ℝ, 0 < η → η ≤ 1 →
      ((qptasProgram I ⌈1 / η⌉₊).cost : ℝ) ≤
        C * (2 : ℝ) ^ (a * (η⁻¹) ^ 2 * (Real.logb 2 (N / η)) ^ 2) *
          ((inputLength I : ℝ) + 1) ^ b := by
  obtain ⟨C₂, e₂, hbits⟩ := RS_bits
  obtain ⟨C₃, e₃, hcard⟩ := RS_card
  obtain ⟨C₄, hn⟩ := classes_length_le
  obtain ⟨C, a, b, hC, ha, hasym⟩ := asym (2 ^ 64) 24 C₂ e₂ C₃ e₃ C₄
  refine ⟨C, a, b, hC, ha, ?_⟩
  intro N m I hm hmN η hη hη1
  set k := ⌈1 / η⌉₊ with hkdef
  have hk : 1 ≤ k := one_le_ceil_inv η hη hη1
  have hN : 1 ≤ N := by omega
  set n := (classesL I k).length with hn_def
  apply hasym N m (inputLength I) k n _ η (by omega) hmN hη hη1 rfl (hn I k hN hk)
  set Bb := C₂ * ((N + 1) * (k + 1) * (inputLength I + 1)) ^ e₂
  have hrest : 0 ≤ 2 ^ 40 * (Bb + 1) ^ 8 *
      (C₃ * ((N + 1) * (k + 1)) ^ e₃ * (N + n * (5 * k + 1)) ^ (n * (5 * k + 1)) *
        (N + 1) ^ n + 1) := Nat.zero_le _
  by_cases h1 : m = 1
  · have hc : (qptasProgram I k).cost = ((septProgram I).run (emptyTable N)).cost := by
      simp only [qptasProgram, h1, if_true]
      show _ + 0 = _
      simp
    rw [hc]
    have := sept_cost I
    have hmono : 2 ^ 64 * (N + m + inputLength I + 2) ^ 24 ≤ 2 ^ 64 * (N + m + k + inputLength I + 2) ^ 24 := by
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 24)
    omega
  · have hc : (qptasProgram I k).cost = ((reductionProgram I k).run (emptyTable N)).cost := by
      simp only [qptasProgram, h1, if_false]
      show _ + 0 = _
      simp
    rw [hc]
    have h2 := reduction_cost I k hN hk
    obtain ⟨hG, hS⟩ := hbits I k hm hmN hk
    have h3 := solve_cost I (5 * k) (by omega) (classesL I k) Bb (rel0 (m := m)) (counts0 I k)
      (by simp [counts0]) hG hS
    have h4 := hcard I k hm hmN hk
    rw [← hn_def] at h4
    have h5 : ((reachQ (5 * k) (classesL I k) (counts0 I k).sum (rel0 (m := m)) (counts0 I k)).card + 1)
        ≤ C₃ * ((N + 1) * (k + 1)) ^ e₃ * (N + n * (5 * k + 1)) ^ (n * (5 * k + 1)) *
          (N + 1) ^ n + 1 := by
      have : (RS I k).card = (reachQ (5 * k) (classesL I k) (counts0 I k).sum (rel0 (m := m))
        (counts0 I k)).card := rfl
      omega
    have h6 := Nat.mul_le_mul_left (2 ^ 40 * (Bb + 1) ^ 8) h5
    omega

end QP

open QP in
theorem theorem_1_1_qp :
    ∃ (C a : ℝ) (b : ℕ), 0 < C ∧ 0 < a ∧
      ∀ {N m : ℕ} (I : Instance N m), 0 < m → m < N → ∀ η : ℝ, 0 < η → η ≤ 1 →
        let out := qptasProgram I ⌈1 / η⌉₊
        (out.cost : ℝ) ≤ C * (2 : ℝ) ^ (a * (η⁻¹) ^ 2 * (Real.logb 2 (N / η)) ^ 2) *
          ((inputLength I : ℝ) + 1) ^ b ∧
        ∃ t : PolicyTree N m,
          LookupPolicy out.val (N + 1) out.val.root (fun _ => 0) t ∧
          Admissible I (initialState Finset.univ) t ∧
          treeCost I t ≤ ENNReal.ofReal (1 + η) * optimum I (initialState Finset.univ) := by
  obtain ⟨C, a, b, hC, ha, hrt⟩ := runtime
  refine ⟨C, a, b, hC, ha, ?_⟩
  intro N m I hm hmN η hη hη1
  exact ⟨hrt I hm hmN η hη hη1, correct I hm hmN η hη hη1⟩

end BernoulliQPTAS.Scheduling

open BernoulliQPTAS.Scheduling in
theorem solution :
    ∃ (C a : ℝ) (b : ℕ), 0 < C ∧ 0 < a ∧
      ∀ {N m : ℕ} (I : Instance N m), 0 < m → m < N → ∀ η : ℝ, 0 < η → η ≤ 1 →
        let out := qptasProgram I ⌈1 / η⌉₊
        (out.cost : ℝ) ≤ C * (2 : ℝ) ^ (a * (η⁻¹) ^ 2 * (Real.logb 2 (N / η)) ^ 2) *
          ((inputLength I : ℝ) + 1) ^ b ∧
        ∃ t : PolicyTree N m,
          LookupPolicy out.val (N + 1) out.val.root (fun _ => 0) t ∧
          Admissible I (initialState Finset.univ) t ∧
          treeCost I t ≤ ENNReal.ofReal (1 + η) * optimum I (initialState Finset.univ) :=
  theorem_1_1_qp

