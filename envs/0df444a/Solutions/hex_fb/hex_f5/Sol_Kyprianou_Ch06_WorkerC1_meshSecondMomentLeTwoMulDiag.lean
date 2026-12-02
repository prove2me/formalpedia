-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.meshSecondMomentLeTwoMulDiag
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T14:02:08.947235+00:00
-- url     : https://prove2.me/submissions/6597a512-4b67-41fb-8c57-3140c4adeb67

-- infinite A bound for regular 93e, revision 27c (advisory only, not a 93e submission).
-- Small split file (~480 lines), not a thousands-line monolith.
-- Extends 27b finite A_N<=(1+q)K_N to infinite A<=(1+q)K<=2K via dominated convergence
-- (hSec pattern: pointwise tendsto + domination by infinite square + tendsto_integral).
-- Fixes 27a CEs: integrable_finset_sum, hsq expansion, hSplit via if+sum_comm,
-- hcomm binder, sq_nonneg, Q rewrite.
-- Proves finite A_N plus infinite A<=(1+q)K via limit. Reuses 27b finite proof + hSec limit.
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.RingTheory.FilteredAlgebra.Basic
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Theorems.hex_a0.hex_4d.Thm_Kyprianou_Ch06_WorkerC1_commonRawGreedyMeshRestart
import Theorems.hex_29.hex_d4.Thm_Kyprianou_Ch06_WorkerC1_greedyEpochsAreMaximumContacts
import Theorems.hex_dc.hex_fb.Thm_Kyprianou_Ch06_WorkerC1_meshDiscountExpectationPow
import Theorems.hex_5a.hex_2c.Thm_Kyprianou_Ch06_WorkerC1_meshPairDiscountedMomentFactorisation
import Theorems.hex_30.hex_fd.Thm_Kyprianou_Ch06_WorkerC1_renewalGeometricTsumMean
import Theorems.hex_fb.hex_16.Thm_Kyprianou_Ch06_WorkerC1_discountedMeshMeasurableIntegrable
import Theorems.hex_de.hex_79.Thm_Kyprianou_Ch06_WorkerC1_delayedMeshDiscountGeometricBound
import Theorems.hex_1a.hex_3e.Thm_Kyprianou_Ch06_WorkerC1_meshPotentialBaseProperties
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06

-- Pure Finset triangle helpers (copied from passed splits 28_filter/29_strict/28_upper).
theorem shifted_tail_le_full_range27a
    (N i : Nat) (q : Real) (hq : 0 ≤ q) :
    Finset.sum ((Finset.range N).filter (fun j => i ≤ j)) (fun j => q ^ (j - i)) ≤
      Finset.sum (Finset.range N) (fun l => q ^ l) := by
  classical
  set S := (Finset.range N).filter (fun j => i ≤ j) with hS
  set f : Nat → Nat := fun j => j - i with hf
  have hinj : Set.InjOn f (↑S : Set Nat) := by
    intro a ha b hb hab
    simp only [hS, Finset.coe_filter, Set.mem_ofPred_eq] at ha hb
    obtain ⟨_, hai⟩ := ha
    obtain ⟨_, hbi⟩ := hb
    simp only [hf] at hab
    omega
  have himg : Finset.image f S ⊆ Finset.range N := by
    intro l hl
    simp only [Finset.mem_image, hS] at hl
    obtain ⟨j, hj, rfl⟩ := hl
    simp only [Finset.mem_filter, Finset.mem_range] at hj
    obtain ⟨hjN, _⟩ := hj
    simp only [Finset.mem_range]
    calc j - i ≤ j := Nat.sub_le j i
      _ < N := hjN
  have hmap : Finset.sum S (fun j => q ^ (j - i)) =
      Finset.sum (Finset.image f S) (fun l => q ^ l) :=
    (Finset.sum_image hinj).symm
  rw [hmap]
  exact Finset.sum_le_sum_of_subset_of_nonneg himg (fun l _ _ => pow_nonneg hq l)

theorem strict_tail_factor27a
    (N j : Nat) (q : Real) (hq : 0 ≤ q) :
    Finset.sum ((Finset.range N).filter (fun i => j < i)) (fun i => q ^ (i - j)) ≤
      q * Finset.sum (Finset.range N) (fun l => q ^ l) := by
  classical
  set S := (Finset.range N).filter (fun i => j < i) with hS
  set f : Nat → Nat := fun i => i - j - 1 with hf
  have hinj : Set.InjOn f (↑S : Set Nat) := by
    intro a ha b hb hab
    simp only [hS, Finset.coe_filter, Set.mem_ofPred_eq] at ha hb
    obtain ⟨_, hai⟩ := ha
    obtain ⟨_, hbi⟩ := hb
    simp only [hf] at hab
    omega
  have himg : Finset.image f S ⊆ Finset.range N := by
    intro l hl
    simp only [Finset.mem_image, hS] at hl
    obtain ⟨i, hi, rfl⟩ := hl
    simp only [Finset.mem_filter, Finset.mem_range] at hi
    obtain ⟨hiN, _⟩ := hi
    simp only [Finset.mem_range]
    calc i - j - 1 ≤ i := by omega
      _ < N := hiN
  have hexp : ∀ i ∈ S, q ^ (i - j) = q * q ^ (i - j - 1) := by
    intro i hi
    simp only [hS, Finset.mem_filter] at hi
    obtain ⟨_, hji⟩ := hi
    have h : i - j = (i - j - 1) + 1 := by omega
    nth_rewrite 1 [h]
    rw [pow_succ']
  have hsum_eq : Finset.sum S (fun i => q ^ (i - j)) =
      q * Finset.sum (Finset.image f S) (fun l => q ^ l) := by
    have hstep : Finset.sum S (fun i => q * q ^ (f i)) =
        q * Finset.sum S (fun i => q ^ (f i)) := by
      rw [Finset.mul_sum]
    have h1 : Finset.sum S (fun i => q ^ (i - j)) =
        Finset.sum S (fun i => q * q ^ (f i)) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [hexp i hi]
    rw [h1, hstep, Finset.sum_image hinj]
  rw [hsum_eq]
  have hle : Finset.sum (Finset.image f S) (fun l => q ^ l) ≤
      Finset.sum (Finset.range N) (fun l => q ^ l) :=
    Finset.sum_le_sum_of_subset_of_nonneg himg (fun l _ _ => pow_nonneg hq l)
  exact mul_le_mul_of_nonneg_left hle hq

theorem finite_A_le27a
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real)
    (hX : IsRealLevyProcess P X)
    (hF : IsFiltration F ∧ IsRightContinuousFiltration F)
    (hComplete : ∀ (t : NNReal) (A : Set Omega), P A = 0 →
      @MeasurableSet Omega (F t) A)
    (hAdapted : ∀ t : NNReal,
      @Measurable Omega Real (F t) inferInstance (X t))
    (hIndependentOfPast : ∀ (s : NNReal) (k : Nat)
      (times : Fin k → NNReal) (A : Fin k → Set Real)
      (B : Set Omega),
      (∀ i, MeasurableSet (A i)) →
      @MeasurableSet Omega (F s) B →
      P {omega | omega ∈ B ∧
        (∀ i : Fin k,
          X (s + times i) omega - X s omega ∈ A i)} =
      P B *
        P {omega | ∀ i : Fin k, X (times i) omega ∈ A i})
    (d c : Nat → NNReal) (T : Nat → Nat → Omega → WithTop NNReal)
    (hd : ∀ n, 0 < d n) (hc : ∀ n, 0 < c n)
    (hT0 : ∀ n w, T n 0 w = 0)
    (hRec : ∀ n i w, T n (i+1) w =
      sInf ((fun r : NNReal => (r : WithTop NNReal)) ''
        {r | T n i w + (d n : WithTop NNReal) < (r : WithTop NNReal) ∧
          r ∈ MaximumContactTimes X w}))
    (hStop : ∀ n i, IsStopTime F (T n i))
    (hNorm : ∀ n, c n = (1 - ∫ w, (if T n 1 w = ⊤ then 0 else
        Real.exp (-(((T n 1 w).untopD 0 : NNReal) : Real))) ∂P).toNNReal)
    (k N : Nat) :
    (∫ w, (((c k : Real) * ∑ i ∈ Finset.range N, (if T k i w = ⊤ then (0 : Real) else
        Real.exp (-(((T k i w).untopD 0 : NNReal) : Real))))^2) ∂P) ≤
      (1 + (∫ w, (if T k 1 w = ⊤ then (0 : Real) else
        Real.exp (-(((T k 1 w).untopD 0 : NNReal) : Real))) ∂P)) *
      (∑ i ∈ Finset.range N, (c k : Real) *
        (∫ w, (((if T k i w = ⊤ then (0 : Real) else
          Real.exp (-(((T k i w).untopD 0 : NNReal) : Real))))^2) ∂P)) := by
  classical
  obtain ⟨H, hHm, hRawT, hRestart⟩ :=
    Kyprianou.Ch06.WorkerC1.commonRawGreedyMeshRestart P F X hX hF hComplete hAdapted
      hIndependentOfPast d T hT0 hRec
  have hatt : ∀ᵐ w ∂P, ∀ n i, T n i w ≠ ⊤ →
      (T n i w).untopD 0 ∈ MaximumContactTimes X w :=
    Kyprianou.Ch06.WorkerC1.greedyEpochsAreMaximumContacts P F X hX hF hComplete d T hT0 hRec
  have hstep : ∀ n i w, T n i w + (d n : WithTop NNReal) ≤ T n (i + 1) w := by
    intro n i w
    rw [hRec n i w]
    apply le_sInf
    rintro _ ⟨r, ⟨hr_lt, _⟩, rfl⟩
    exact le_of_lt hr_lt
  -- Setup D, q, e, measurability, integrability, renewal mean, factorisation.
  set D : Nat → Omega → Real := fun i w =>
    (if T k i w = ⊤ then (0 : Real) else
      Real.exp (-(((T k i w).untopD 0 : NNReal) : Real))) with hDdef
  set q : Real := (∫ w, D 1 w ∂P) with hqdef
  set e : Nat → Real := fun i => (∫ w, ((D i w)^2) ∂P) with hedef
  have hDnn : ∀ i w, 0 ≤ D i w := by
    intro i w; simp only [hDdef]; split_ifs with h <;> [exact le_refl 0; exact Real.exp_nonneg _]
  have hDle : ∀ i w, D i w ≤ 1 := by
    intro i w; simp only [hDdef]; split_ifs with h
    · exact zero_le_one
    · rw [Real.exp_le_one_iff]; apply neg_nonpos.mpr; positivity
  have hDmeas : ∀ i, Measurable (D i) := fun i =>
    (Kyprianou.Ch06.WorkerC1.discountedMeshMeasurableIntegrable
      P F hF.1 (d k) (c k) (hd k) (T k) (hStop k)
      (fun i w => hstep k i w)).1 i
  have hDint : ∀ i, Integrable (D i) P := fun i =>
    (integrable_const (1 : Real)).mono' (hDmeas i).aestronglyMeasurable
      (Filter.Eventually.of_forall fun w => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hDnn i w)]; exact hDle i w)
  have hD2meas : ∀ i, Measurable (fun w => ((D i w)^2)) := fun i => (hDmeas i).pow_const 2
  have hD2int : ∀ i, Integrable (fun w => ((D i w)^2)) P := fun i =>
    (integrable_const (1 : Real)).mono' (hD2meas i).aestronglyMeasurable
      (Filter.Eventually.of_forall fun w => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        have h1 := hDle i w; have h0 := hDnn i w; nlinarith)
  have hq_nn : 0 ≤ q := integral_nonneg fun w => hDnn 1 w
  have hq_le : q ≤ 1 := by
    calc q = (∫ w, D 1 w ∂P) := rfl
      _ ≤ ∫ _ : Omega, (1 : Real) ∂P :=
        integral_mono (hDint 1) (integrable_const (1 : Real)) (fun w => hDle 1 w)
      _ = 1 := by simp
  have hq_lt : q < 1 := by
    have hcpos : (0 : Real) < (c k : Real) := by exact_mod_cast hc k
    have heq : (c k : Real) = 1 - q := by
      have h := congrArg (fun x : NNReal => (x : Real)) (hNorm k)
      rw [Real.coe_toNNReal _ (sub_nonneg.mpr hq_le)] at h
      simp only [hDdef, hqdef] at h ⊢; exact h
    linarith
  have hc_eq : (c k : Real) = 1 - q := by
    have h := congrArg (fun x : NNReal => (x : Real)) (hNorm k)
    rw [Real.coe_toNNReal _ (sub_nonneg.mpr hq_le)] at h
    simp only [hDdef, hqdef] at h ⊢; exact h
  have hexp : ∀ i, (∫ w, D i w ∂P) = q ^ i := fun i => by
    have h := Kyprianou.Ch06.WorkerC1.meshDiscountExpectationPow P F X hX hF
      hIndependentOfPast d T hT0 hRec hStop H hHm hRawT hRestart hatt hstep k i
    simp only [hDdef, hqdef] at h ⊢; exact h
  have hFact : ∀ i kk, (∫ w, D i w * D (i + kk) w ∂P) = e i * q ^ kk := by
    intro i kk
    have hfac := Kyprianou.Ch06.WorkerC1.meshPairDiscountedMomentFactorisation
      P F X hX hF hComplete hAdapted hIndependentOfPast d T hT0 hRec hStop k i kk
    -- Unfold local D/e to match the theorem's if-then-else D.
    simp only [hDdef, hedef] at hfac ⊢
    have hexp_k : (∫ w, (if T k kk w = ⊤ then (0 : Real) else
        Real.exp (-(((T k kk w).untopD 0 : NNReal) : Real))) ∂P) = q ^ kk := by
      simp only [hDdef, hqdef] at hexp ⊢
      exact hexp kk
    -- hfac : ∫ D_i*D_{i+k} = (∫ D_i^2) * (∫ D_k) ; rewrite second factor via hexp.
    rw [hexp_k] at hfac
    exact hfac
  -- Finite double-sum expansion: A_N = c^2 * (T1 + T2).
  have hProdInt : ∀ i j, Integrable (fun w => D i w * D j w) P := by
    intro i j
    have hmeas : Measurable (fun w => D i w * D j w) := (hDmeas i).mul (hDmeas j)
    apply (integrable_const (1 : Real)).mono' hmeas.aestronglyMeasurable
    filter_upwards with w
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hDnn i w) (hDnn j w))]
    calc D i w * D j w ≤ 1 * 1 := mul_le_mul (hDle i w) (hDle j w) (hDnn j w) zero_le_one
      _ = 1 := mul_one 1
  have hA_eq : (∫ w, (((c k : Real) * ∑ i ∈ Finset.range N, D i w)^2) ∂P) =
      (c k : Real)^2 * (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, (∫ w, D i w * D j w ∂P)) := by
    have hsq : ∀ w, (((c k : Real) * ∑ i ∈ Finset.range N, D i w)^2) =
        (c k : Real)^2 * (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, D i w * D j w) := by
      intro w
      calc (((c k : Real) * ∑ i ∈ Finset.range N, D i w)^2)
          = (c k : Real)^2 * (∑ i ∈ Finset.range N, D i w)^2 := by rw [mul_pow]
        _ = (c k : Real)^2 * ((∑ i ∈ Finset.range N, D i w) * (∑ j ∈ Finset.range N, D j w)) := by
            rw [pow_two (∑ i ∈ Finset.range N, D i w)]
        _ = (c k : Real)^2 * (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, D i w * D j w) := by
            rw [Finset.sum_mul_sum]
    simp_rw [hsq, integral_const_mul]
    congr 1
    have hIntInner : ∀ i ∈ Finset.range N, Integrable (fun w => ∑ j ∈ Finset.range N, D i w * D j w) P := by
      intro i _
      exact MeasureTheory.integrable_finsetSum _ (fun j _ => hProdInt i j)
    have hIntOuter : Integrable (fun w => ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, D i w * D j w) P := by
      exact MeasureTheory.integrable_finsetSum _ (fun i _ => hIntInner i (by assumption))
    -- Manual interchange to avoid deprecated-lemma side-goal shape issues.
    have h1 : (∫ w, ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, D i w * D j w ∂P) =
        ∑ i ∈ Finset.range N, ∫ w, ∑ j ∈ Finset.range N, D i w * D j w ∂P := by
      exact MeasureTheory.integral_finsetSum _ (fun i hi => hIntInner i hi)
    have h2 : ∀ i ∈ Finset.range N, (∫ w, ∑ j ∈ Finset.range N, D i w * D j w ∂P) =
        ∑ j ∈ Finset.range N, ∫ w, D i w * D j w ∂P := by
      intro i hi
      exact MeasureTheory.integral_finsetSum _ (fun j _ => hProdInt i j)
    rw [h1]
    exact Finset.sum_congr rfl (fun i hi => h2 i hi)
  -- Split full double sum into upper (i<=j) and strict lower (j<i).
  set T1 : Real := ∑ i ∈ Finset.range N, ∑ j ∈ (Finset.range N).filter (fun j => i ≤ j), (∫ w, D i w * D j w ∂P) with hT1def
  set T2 : Real := ∑ j ∈ Finset.range N, ∑ i ∈ (Finset.range N).filter (fun i => j < i), (∫ w, D i w * D j w ∂P) with hT2def
  have hSplit : (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, (∫ w, D i w * D j w ∂P)) = T1 + T2 := by
    simp only [hT1def, hT2def]
    calc (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, (∫ w, D i w * D j w ∂P))
        = ∑ i ∈ Finset.range N, ((∑ j ∈ (Finset.range N).filter (fun j => i ≤ j), (∫ w, D i w * D j w ∂P)) +
          (∑ j ∈ (Finset.range N).filter (fun j => ¬ i ≤ j), (∫ w, D i w * D j w ∂P))) := by
          apply Finset.sum_congr rfl; intro i _
          exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
      _ = (∑ i ∈ Finset.range N, ∑ j ∈ (Finset.range N).filter (fun j => i ≤ j), (∫ w, D i w * D j w ∂P)) +
          (∑ i ∈ Finset.range N, ∑ j ∈ (Finset.range N).filter (fun j => ¬ i ≤ j), (∫ w, D i w * D j w ∂P)) := by
          rw [Finset.sum_add_distrib]
      _ = T1 + T2 := by
          congr 1
          -- Both sides sum the pairs (i,j) with j < i; rewrite filters to `if`
          -- so the inner range no longer depends on the outer index, then swap.
          have hU_if : (∑ i ∈ Finset.range N, ∑ j ∈ (Finset.range N).filter (fun j => ¬ i ≤ j), (∫ w, D i w * D j w ∂P)) =
              ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, (if j < i then (∫ w, D i w * D j w ∂P) else 0) := by
            apply Finset.sum_congr rfl; intro i _
            rw [Finset.sum_filter]
            apply Finset.sum_congr rfl; intro j _
            simp only [not_le]
          have hT2_if : T2 =
              ∑ j ∈ Finset.range N, ∑ i ∈ Finset.range N, (if j < i then (∫ w, D i w * D j w ∂P) else 0) := by
            simp only [hT2def]
            apply Finset.sum_congr rfl; intro j _
            rw [Finset.sum_filter]
          rw [hU_if, hT2_if, Finset.sum_comm]
  -- Bound T1 <= S * Q and T2 <= S * q * Q via factorisation + triangle helpers.
  set S : Real := ∑ i ∈ Finset.range N, e i with hSdef
  set Q : Real := ∑ l ∈ Finset.range N, q ^ l with hQdef
  have hQpos : 0 ≤ Q := Finset.sum_nonneg (fun l _ => pow_nonneg hq_nn l)
  have hSnn : 0 ≤ S := Finset.sum_nonneg (fun i _ => integral_nonneg (fun w => sq_nonneg (D i w)))
  have hT1_le : T1 ≤ S * Q := by
    simp only [hT1def, hSdef, hQdef]
    calc (∑ i ∈ Finset.range N, ∑ j ∈ (Finset.range N).filter (fun j => i ≤ j), (∫ w, D i w * D j w ∂P))
        = ∑ i ∈ Finset.range N, (e i * ∑ j ∈ (Finset.range N).filter (fun j => i ≤ j), q ^ (j - i)) := by
          apply Finset.sum_congr rfl; intro i hi
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro j hj
          simp only [Finset.mem_filter, Finset.mem_range] at hj
          obtain ⟨hjN, hij⟩ := hj
          have hji : j = i + (j - i) := (Nat.add_sub_cancel' hij).symm
          have hE : (∫ w, D i w * D j w ∂P) = e i * q ^ (j - i) := by
            conv_lhs => rw [hji]
            exact hFact i (j - i)
          rw [hE]
      _ ≤ ∑ i ∈ Finset.range N, (e i * Q) := by
          apply Finset.sum_le_sum; intro i _
          apply mul_le_mul_of_nonneg_left _ (integral_nonneg (fun w => sq_nonneg (D i w)))
          calc (∑ j ∈ (Finset.range N).filter (fun j => i ≤ j), q ^ (j - i))
              ≤ ∑ l ∈ Finset.range N, q ^ l := shifted_tail_le_full_range27a N i q hq_nn
            _ = Q := rfl
      _ = S * Q := by rw [Finset.sum_mul]
  have hT2_le : T2 ≤ S * (q * Q) := by
    simp only [hT2def, hSdef, hQdef]
    calc (∑ j ∈ Finset.range N, ∑ i ∈ (Finset.range N).filter (fun i => j < i), (∫ w, D i w * D j w ∂P))
        = ∑ j ∈ Finset.range N, (e j * ∑ i ∈ (Finset.range N).filter (fun i => j < i), q ^ (i - j)) := by
          apply Finset.sum_congr rfl; intro j hj
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro i hi
          simp only [Finset.mem_filter, Finset.mem_range] at hi
          obtain ⟨hiN, hji⟩ := hi
          have hij : i = j + (i - j) := (Nat.add_sub_cancel' (Nat.le_of_lt hji)).symm
          have hcomm : ∀ w, D i w * D j w = D j w * D i w := fun w => mul_comm _ _
          -- Use commutativity + factorisation with base j.
          have hE : (∫ w, D i w * D j w ∂P) = e j * q ^ (i - j) := by
            have hsym : (∫ w, D i w * D j w ∂P) = (∫ w, D j w * D i w ∂P) := by
              apply integral_congr_ae; filter_upwards with w; exact mul_comm _ _
            rw [hsym]
            conv_lhs => rw [hij]
            exact hFact j (i - j)
          rw [hE]
      _ ≤ ∑ j ∈ Finset.range N, (e j * (q * Q)) := by
          apply Finset.sum_le_sum; intro j _
          apply mul_le_mul_of_nonneg_left _ (integral_nonneg (fun w => sq_nonneg (D j w)))
          calc (∑ i ∈ (Finset.range N).filter (fun i => j < i), q ^ (i - j))
              ≤ q * ∑ l ∈ Finset.range N, q ^ l := strict_tail_factor27a N j q hq_nn
            _ = q * Q := rfl
      _ = S * (q * Q) := by rw [Finset.sum_mul]
  -- Q <= 1/c via geometric mean.
  have hQ_le : Q ≤ 1 / (c k : Real) := by
    have hsum_q : Summable (fun i => q ^ i) := summable_geometric_of_lt_one hq_nn hq_lt
    have hgeom := Kyprianou.Ch06.WorkerC1.renewalGeometricTsumMean q hq_nn hq_lt
    have hle : Q ≤ ∑' i, q ^ i := hsum_q.sum_le_tsum _ (fun i _ => pow_nonneg hq_nn i)
    have htsum : (∑' i, q ^ i) = 1 / (c k : Real) := by
      have hne : (1 - q) ≠ 0 := by linarith
      have hc_eq' : (c k : Real) = 1 - q := hc_eq
      rw [hc_eq'] at ⊢
      field_simp at hgeom ⊢
      linarith
    linarith
  -- Assemble A_N <= (1+q) K_N via triangle algebra.
  have hc_pos : 0 < (c k : Real) := by exact_mod_cast hc k
  have hKeq : (∑ i ∈ Finset.range N, (c k : Real) * e i) = (c k : Real) * S := by
    rw [Finset.mul_sum]
  have hAeq : (c k : Real)^2 * (T1 + T2) =
      (c k : Real)^2 * T1 + (c k : Real)^2 * T2 := by ring
  have hT1_le' : T1 ≤ S * (1 / (c k : Real)) := by
    calc T1 ≤ S * Q := hT1_le
      _ ≤ S * (1 / (c k : Real)) := mul_le_mul_of_nonneg_left hQ_le hSnn
  have hT2_le' : T2 ≤ S * (q / (c k : Real)) := by
    calc T2 ≤ S * (q * Q) := hT2_le
      _ = S * (q * Q) := rfl
      _ ≤ S * (q * (1 / (c k : Real))) := by
        apply mul_le_mul_of_nonneg_left _ hSnn
        exact mul_le_mul_of_nonneg_left hQ_le hq_nn
      _ = S * (q / (c k : Real)) := by ring
  have hK_N : (∑ i ∈ Finset.range N, (c k : Real) * e i) = (c k : Real) * S := hKeq
  have hA_N_eq : (c k : Real)^2 * (T1 + T2) =
      (c k : Real)^2 * T1 + (c k : Real)^2 * T2 := hAeq
  have hFinal : (c k : Real)^2 * (T1 + T2) ≤ (1 + q) * ((c k : Real) * S) := by
    have hc_ne : (c k : Real) ≠ 0 := ne_of_gt hc_pos
    have e1 : (c k : Real)^2 * (S * (1 / (c k : Real))) = 1 * ((c k : Real) * S) := by
      field_simp
    have e2 : (c k : Real)^2 * (S * (q / (c k : Real))) = q * ((c k : Real) * S) := by
      field_simp
    have h1 : (c k : Real)^2 * T1 ≤ 1 * ((c k : Real) * S) := by
      calc (c k : Real)^2 * T1 ≤ (c k : Real)^2 * (S * (1 / (c k : Real))) :=
            mul_le_mul_of_nonneg_left hT1_le' (sq_nonneg _)
        _ = 1 * ((c k : Real) * S) := e1
    have h2 : (c k : Real)^2 * T2 ≤ q * ((c k : Real) * S) := by
      calc (c k : Real)^2 * T2 ≤ (c k : Real)^2 * (S * (q / (c k : Real))) :=
            mul_le_mul_of_nonneg_left hT2_le' (sq_nonneg _)
        _ = q * ((c k : Real) * S) := e2
    linarith
  calc (∫ w, (((c k : Real) * ∑ i ∈ Finset.range N, D i w)^2) ∂P)
      = (c k : Real)^2 * (T1 + T2) := by rw [hA_eq, hSplit]
    _ ≤ (1 + q) * ((c k : Real) * S) := hFinal
    _ = (1 + q) * (∑ i ∈ Finset.range N, (c k : Real) * e i) := by rw [hK_N]
    _ = (1 + (∫ w, D 1 w ∂P)) * (∑ i ∈ Finset.range N, (c k : Real) * e i) := by rfl

-- Infinite envelope: A = ∫ (c ∑' D)^2 ≤ (1+q) K ≤ 2K, via finite bounds + dominated convergence.
-- Uses hSec-style pointwise tendsto (summable geometric tail) and domination by infinite square
-- (integrable via meshPotentialBaseProperties). Keeps file small; C bound remains for 27d.
theorem infinite_A_le27c
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real)
    (hX : IsRealLevyProcess P X)
    (hF : IsFiltration F ∧ IsRightContinuousFiltration F)
    (hComplete : ∀ (t : NNReal) (A : Set Omega), P A = 0 →
      @MeasurableSet Omega (F t) A)
    (hAdapted : ∀ t : NNReal,
      @Measurable Omega Real (F t) inferInstance (X t))
    (hIndependentOfPast : ∀ (s : NNReal) (k : Nat)
      (times : Fin k → NNReal) (A : Fin k → Set Real) (B : Set Omega),
      (∀ i, MeasurableSet (A i)) →
      @MeasurableSet Omega (F s) B →
      P {omega | omega ∈ B ∧
        (∀ i : Fin k,
          X (s + times i) omega - X s omega ∈ A i)} =
      P B *
        P {omega | ∀ i : Fin k, X (times i) omega ∈ A i})
    (d c : Nat → NNReal) (T : Nat → Nat → Omega → WithTop NNReal)
    (hd : ∀ n, 0 < d n) (hc : ∀ n, 0 < c n)
    (hclim : Tendsto c atTop (nhds 0))
    (hT0 : ∀ n w, T n 0 w = 0)
    (hRec : ∀ n i w, T n (i+1) w =
      sInf ((fun r : NNReal => (r : WithTop NNReal)) ''
        {r | T n i w + (d n : WithTop NNReal) < (r : WithTop NNReal) ∧
          r ∈ MaximumContactTimes X w}))
    (hStop : ∀ n i, IsStopTime F (T n i))
    (hNorm : ∀ n, c n = (1 - ∫ w, (if T n 1 w = ⊤ then 0 else
        Real.exp (-(((T n 1 w).untopD 0 : NNReal) : Real))) ∂P).toNNReal)
    (k : Nat) :
    (∫ w, (((c k : Real) * ∑' i, (if T k i w = ⊤ then (0 : Real) else
      Real.exp (-(((T k i w).untopD 0 : NNReal) : Real))))^2) ∂P) ≤
      (1 + (∫ w, (if T k 1 w = ⊤ then (0 : Real) else
        Real.exp (-(((T k 1 w).untopD 0 : NNReal) : Real))) ∂P)) *
      (∑' i, (c k : Real) * (∫ w, (((if T k i w = ⊤ then (0 : Real) else
        Real.exp (-(((T k i w).untopD 0 : NNReal) : Real))))^2) ∂P)) := by
  classical
  obtain ⟨H, hHm, hRawT, hRestart⟩ :=
    Kyprianou.Ch06.WorkerC1.commonRawGreedyMeshRestart P F X hX hF hComplete hAdapted
      hIndependentOfPast d T hT0 hRec
  have hatt : ∀ᵐ w ∂P, ∀ n i, T n i w ≠ ⊤ →
      (T n i w).untopD 0 ∈ MaximumContactTimes X w :=
    Kyprianou.Ch06.WorkerC1.greedyEpochsAreMaximumContacts P F X hX hF hComplete d T hT0 hRec
  have hstep : ∀ n i w, T n i w + (d n : WithTop NNReal) ≤ T n (i + 1) w := by
    intro n i w
    rw [hRec n i w]
    apply le_sInf
    rintro _ ⟨r, ⟨hr_lt, _⟩, rfl⟩
    exact le_of_lt hr_lt
  -- Finite envelope for each N via the theorem above.
  have hEach : ∀ N, (∫ w, (((c k : Real) * ∑ i ∈ Finset.range N,
      (if T k i w = ⊤ then (0 : Real) else
        Real.exp (-(((T k i w).untopD 0 : NNReal) : Real))))^2) ∂P) ≤
      (1 + (∫ w, (if T k 1 w = ⊤ then (0 : Real) else
        Real.exp (-(((T k 1 w).untopD 0 : NNReal) : Real))) ∂P)) *
      (∑ i ∈ Finset.range N, (c k : Real) *
        (∫ w, (((if T k i w = ⊤ then (0 : Real) else
          Real.exp (-(((T k i w).untopD 0 : NNReal) : Real))))^2) ∂P)) := by
    intro N
    exact finite_A_le27a P F X hX hF hComplete hAdapted hIndependentOfPast
      d c T hd hc hT0 hRec hStop hNorm k N
  -- Setup for dominated convergence: measurability, summability, domination.
  have hPot := Kyprianou.Ch06.WorkerC1.meshPotentialBaseProperties P F X hX hF hComplete
    hAdapted hIndependentOfPast d c hd hc hclim T hT0 hRec hStop hNorm
  have hV2int : Integrable (fun w : Omega => (((c k : Real) * ∑' i,
      (if T k i w = ⊤ then (0 : Real) else
        Real.exp (-(((T k i w).untopD 0 : NNReal) : Real))))^2)) P :=
    (hPot.1 k).2.1
  have hDmeas : ∀ i, Measurable (fun w : Omega =>
      (if T k i w = ⊤ then (0 : Real) else
        Real.exp (-(((T k i w).untopD 0 : NNReal) : Real)))) := by
    intro i
    exact (Kyprianou.Ch06.WorkerC1.discountedMeshMeasurableIntegrable
      P F hF.1 (d k) (c k) (hd k) (T k) (hStop k)
      (fun i w => hstep k i w)).1 i
  have hDnn : ∀ i w, 0 ≤ (if T k i w = ⊤ then (0 : Real) else
      Real.exp (-(((T k i w).untopD 0 : NNReal) : Real))) := by
    intro i w; split_ifs with h <;> [exact le_refl 0; exact Real.exp_nonneg _]
  have hSumm : ∀ w, Summable (fun i => (if T k i w = ⊤ then (0 : Real) else
      Real.exp (-(((T k i w).untopD 0 : NNReal) : Real)))) := by
    intro w
    exact (Kyprianou.Ch06.WorkerC1.delayedMeshDiscountGeometricBound
      (fun i => T k i w) (d k) (hd k) (fun i => hstep k i w)).2.1
  have hc_nn : (0 : Real) ≤ (c k : Real) := by exact_mod_cast (hc k).le
  have hFN_le : ∀ (N : Nat) (w : Omega),
      (((c k : Real) * ∑ i ∈ Finset.range N, (if T k i w = ⊤ then (0 : Real) else
        Real.exp (-(((T k i w).untopD 0 : NNReal) : Real))))^2) ≤
      (((c k : Real) * ∑' i, (if T k i w = ⊤ then (0 : Real) else
        Real.exp (-(((T k i w).untopD 0 : NNReal) : Real))))^2) := by
    intro N w
    have hsum_nn : 0 ≤ ∑ i ∈ Finset.range N, (if T k i w = ⊤ then (0 : Real) else
        Real.exp (-(((T k i w).untopD 0 : NNReal) : Real))) :=
      Finset.sum_nonneg (fun i _ => hDnn i w)
    apply pow_le_pow_left₀ (mul_nonneg hc_nn hsum_nn)
    apply mul_le_mul_of_nonneg_left _ hc_nn
    exact (hSumm w).sum_le_tsum _ (fun i _ => hDnn i w)
  have hTend_pt : ∀ w, Filter.Tendsto (fun N : Nat => (((c k : Real) *
      ∑ i ∈ Finset.range N, (if T k i w = ⊤ then (0 : Real) else
        Real.exp (-(((T k i w).untopD 0 : NNReal) : Real))))^2))
      Filter.atTop (nhds (((c k : Real) * ∑' i, (if T k i w = ⊤ then (0 : Real) else
        Real.exp (-(((T k i w).untopD 0 : NNReal) : Real))))^2)) := by
    intro w
    have h1 : Filter.Tendsto (fun N : Nat => ∑ i ∈ Finset.range N,
        (if T k i w = ⊤ then (0 : Real) else
          Real.exp (-(((T k i w).untopD 0 : NNReal) : Real))))
      Filter.atTop (nhds (∑' i, (if T k i w = ⊤ then (0 : Real) else
        Real.exp (-(((T k i w).untopD 0 : NNReal) : Real))))) :=
      (hSumm w).hasSum.tendsto_sum_nat
    exact (h1.const_mul (c k : Real)).pow 2
  have hAES : ∀ N : Nat, AEStronglyMeasurable (fun w : Omega => (((c k : Real) *
      ∑ i ∈ Finset.range N, (if T k i w = ⊤ then (0 : Real) else
        Real.exp (-(((T k i w).untopD 0 : NNReal) : Real))))^2)) P := by
    intro N
    apply Measurable.aestronglyMeasurable
    apply Measurable.pow_const
    apply Measurable.const_mul
    exact Finset.measurable_sum _ fun i _ => hDmeas i
  have hDom : ∀ N : Nat, ∀ᵐ w ∂P, ‖(((c k : Real) *
      ∑ i ∈ Finset.range N, (if T k i w = ⊤ then (0 : Real) else
        Real.exp (-(((T k i w).untopD 0 : NNReal) : Real))))^2)‖ ≤
      (((c k : Real) * ∑' i, (if T k i w = ⊤ then (0 : Real) else
        Real.exp (-(((T k i w).untopD 0 : NNReal) : Real))))^2) := by
    intro N
    filter_upwards with w
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hFN_le N w
  have hTend_ae : ∀ᵐ w ∂P, Filter.Tendsto (fun N : Nat => (((c k : Real) *
      ∑ i ∈ Finset.range N, (if T k i w = ⊤ then (0 : Real) else
        Real.exp (-(((T k i w).untopD 0 : NNReal) : Real))))^2))
      Filter.atTop (nhds (((c k : Real) * ∑' i, (if T k i w = ⊤ then (0 : Real) else
        Real.exp (-(((T k i w).untopD 0 : NNReal) : Real))))^2)) := by
    filter_upwards with w
    exact hTend_pt w
  have hTend_int := MeasureTheory.tendsto_integral_of_dominated_convergence
    (fun w : Omega => (((c k : Real) * ∑' i, (if T k i w = ⊤ then (0 : Real) else
      Real.exp (-(((T k i w).untopD 0 : NNReal) : Real))))^2))
    hAES hV2int hDom hTend_ae
  -- Right-hand side converges: K_N → K via D^2 ≤ D + renewal mean (hKle pattern in 25).
  have hDle : ∀ i w, (if T k i w = ⊤ then (0 : Real) else
      Real.exp (-(((T k i w).untopD 0 : NNReal) : Real))) ≤ 1 := by
    intro i w; split_ifs with h
    · exact zero_le_one
    · rw [Real.exp_le_one_iff]; apply neg_nonpos.mpr; positivity
  have hDint : ∀ i, Integrable (fun w : Omega =>
      (if T k i w = ⊤ then (0 : Real) else
        Real.exp (-(((T k i w).untopD 0 : NNReal) : Real)))) P := by
    intro i
    apply (integrable_const (1 : Real)).mono' (hDmeas i).aestronglyMeasurable
    filter_upwards with w
    rw [Real.norm_eq_abs, abs_of_nonneg (hDnn i w)]
    exact hDle i w
  have hD2meas : ∀ i, Measurable (fun w : Omega =>
      (((if T k i w = ⊤ then (0 : Real) else
        Real.exp (-(((T k i w).untopD 0 : NNReal) : Real))))^2)) :=
    fun i => (hDmeas i).pow_const 2
  have hD2int : ∀ i, Integrable (fun w : Omega =>
      (((if T k i w = ⊤ then (0 : Real) else
        Real.exp (-(((T k i w).untopD 0 : NNReal) : Real))))^2)) P := by
    intro i
    apply (integrable_const (1 : Real)).mono' (hD2meas i).aestronglyMeasurable
    filter_upwards with w
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h1 := hDle i w; have h0 := hDnn i w; nlinarith
  have hq_le0 : (∫ w, (if T k 1 w = ⊤ then (0 : Real) else
      Real.exp (-(((T k 1 w).untopD 0 : NNReal) : Real))) ∂P) ≤ 1 := by
    calc _ ≤ ∫ _ : Omega, (1 : Real) ∂P :=
          integral_mono (hDint 1) (integrable_const (1 : Real)) (fun w => hDle 1 w)
      _ = 1 := by simp
  have hq_nn0 : 0 ≤ (∫ w, (if T k 1 w = ⊤ then (0 : Real) else
      Real.exp (-(((T k 1 w).untopD 0 : NNReal) : Real))) ∂P) :=
    integral_nonneg fun w => hDnn 1 w
  have hq_lt0 : (∫ w, (if T k 1 w = ⊤ then (0 : Real) else
      Real.exp (-(((T k 1 w).untopD 0 : NNReal) : Real))) ∂P) < 1 := by
    have hcpos : (0 : Real) < (c k : Real) := by exact_mod_cast hc k
    have heq : (c k : Real) = 1 - (∫ w, (if T k 1 w = ⊤ then (0 : Real) else
        Real.exp (-(((T k 1 w).untopD 0 : NNReal) : Real))) ∂P) := by
      have h := congrArg (fun x : NNReal => (x : Real)) (hNorm k)
      rw [Real.coe_toNNReal _ (sub_nonneg.mpr hq_le0)] at h
      exact h
    linarith
  set q0 := (∫ w, (if T k 1 w = ⊤ then (0 : Real) else
    Real.exp (-(((T k 1 w).untopD 0 : NNReal) : Real))) ∂P) with hq0def
  have hexp0 : ∀ i, (∫ w, (if T k i w = ⊤ then (0 : Real) else
      Real.exp (-(((T k i w).untopD 0 : NNReal) : Real))) ∂P) = q0 ^ i := by
    intro i
    have h := Kyprianou.Ch06.WorkerC1.meshDiscountExpectationPow P F X hX hF
      hIndependentOfPast d T hT0 hRec hStop H hHm hRawT hRestart hatt hstep k i
    rw [hq0def]; exact h
  have he_le0 : ∀ i, (∫ w, (((if T k i w = ⊤ then (0 : Real) else
      Real.exp (-(((T k i w).untopD 0 : NNReal) : Real))))^2) ∂P) ≤ q0 ^ i := by
    intro i
    calc _ ≤ (∫ w, (if T k i w = ⊤ then (0 : Real) else
        Real.exp (-(((T k i w).untopD 0 : NNReal) : Real))) ∂P) :=
          integral_mono (hD2int i) (hDint i) (fun w => by
            have h0 := hDnn i w; have h1 := hDle i w; nlinarith)
      _ = q0 ^ i := by rw [hq0def]; exact hexp0 i
  have he_nn0 : ∀ i, 0 ≤ (∫ w, (((if T k i w = ⊤ then (0 : Real) else
      Real.exp (-(((T k i w).untopD 0 : NNReal) : Real))))^2) ∂P) :=
    fun i => integral_nonneg fun w => by positivity
  have hsum_q0 : Summable (fun i => q0 ^ i) :=
    summable_geometric_of_lt_one hq_nn0 hq_lt0
  have hsum_e0 : Summable (fun i => (∫ w, (((if T k i w = ⊤ then (0 : Real) else
      Real.exp (-(((T k i w).untopD 0 : NNReal) : Real))))^2) ∂P)) :=
    Summable.of_nonneg_of_le he_nn0 he_le0 hsum_q0
  have hK_tend : Filter.Tendsto (fun N => (1 + (∫ w, (if T k 1 w = ⊤ then (0 : Real) else
      Real.exp (-(((T k 1 w).untopD 0 : NNReal) : Real))) ∂P)) *
      (∑ i ∈ Finset.range N, (c k : Real) *
        (∫ w, (((if T k i w = ⊤ then (0 : Real) else
          Real.exp (-(((T k i w).untopD 0 : NNReal) : Real))))^2) ∂P)))
      Filter.atTop (nhds ((1 + (∫ w, (if T k 1 w = ⊤ then (0 : Real) else
        Real.exp (-(((T k 1 w).untopD 0 : NNReal) : Real))) ∂P)) *
      (∑' i, (c k : Real) * (∫ w, (((if T k i w = ⊤ then (0 : Real) else
        Real.exp (-(((T k i w).untopD 0 : NNReal) : Real))))^2) ∂P)))) := by
    apply Filter.Tendsto.const_mul
    exact (hsum_e0.mul_left (c k : Real)).hasSum.tendsto_sum_nat
  exact le_of_tendsto_of_tendsto hTend_int hK_tend (Filter.Eventually.of_forall hEach)



-- Wrapper: (1+q)K ≤ 2K since q ≤ 1, giving An ≤ 2K (advisory only).
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real)
    (hX : IsRealLevyProcess P X)
    (hF : IsFiltration F ∧ IsRightContinuousFiltration F)
    (hComplete : ∀ (t : NNReal) (A : Set Omega), P A = 0 →
      @MeasurableSet Omega (F t) A)
    (hAdapted : ∀ t : NNReal,
      @Measurable Omega Real (F t) inferInstance (X t))
    (hIndependentOfPast : ∀ (s : NNReal) (k : Nat)
      (times : Fin k → NNReal) (A : Fin k → Set Real)
      (B : Set Omega),
      (∀ i, MeasurableSet (A i)) →
      @MeasurableSet Omega (F s) B →
      P {omega | omega ∈ B ∧
        (∀ i : Fin k,
          X (s + times i) omega - X s omega ∈ A i)} =
      P B *
        P {omega | ∀ i : Fin k, X (times i) omega ∈ A i})
    (d c : Nat → NNReal) (T : Nat → Nat → Omega → WithTop NNReal)
    (hd : ∀ n, 0 < d n) (hc : ∀ n, 0 < c n)
    (hclim : Tendsto c atTop (nhds 0))
    (hT0 : ∀ n w, T n 0 w = 0)
    (hRec : ∀ n i w, T n (i+1) w =
      sInf ((fun r : NNReal => (r : WithTop NNReal)) ''
        {r | T n i w + (d n : WithTop NNReal) < (r : WithTop NNReal) ∧
          r ∈ MaximumContactTimes X w}))
    (hStop : ∀ n i, IsStopTime F (T n i))
    (hNorm : ∀ n, c n = (1 - ∫ w, (if T n 1 w = ⊤ then 0 else
        Real.exp (-(((T n 1 w).untopD 0 : NNReal) : Real))) ∂P).toNNReal)
    (k : Nat) :
    (∫ w, (((c k : Real) * ∑' i, (if T k i w = ⊤ then (0 : Real) else
      Real.exp (-(((T k i w).untopD 0 : NNReal) : Real))))^2) ∂P) ≤
      2 * (∑' i, (c k : Real) *
        (∫ w, (((if T k i w = ⊤ then (0 : Real) else
          Real.exp (-(((T k i w).untopD 0 : NNReal) : Real))))^2) ∂P)) := by
  classical
  have hInf := infinite_A_le27c P F X hX hF hComplete hAdapted hIndependentOfPast
    d c T hd hc hclim hT0 hRec hStop hNorm k
  have hDle1 : (∫ w, (if T k 1 w = ⊤ then (0 : Real) else
      Real.exp (-(((T k 1 w).untopD 0 : NNReal) : Real))) ∂P) ≤ 1 := by
    have hmeas : Measurable (fun w : Omega =>
        (if T k 1 w = ⊤ then (0 : Real) else
          Real.exp (-(((T k 1 w).untopD 0 : NNReal) : Real)))) :=
      (Kyprianou.Ch06.WorkerC1.discountedMeshMeasurableIntegrable
        P F hF.1 (d k) (c k) (hd k) (T k) (hStop k)
        (fun i w => by
          rw [hRec k i w]
          apply le_sInf
          rintro _ ⟨r, ⟨hr_lt, _⟩, rfl⟩
          exact le_of_lt hr_lt)).1 1
    have hDint1 : Integrable (fun w : Omega =>
        (if T k 1 w = ⊤ then (0 : Real) else
          Real.exp (-(((T k 1 w).untopD 0 : NNReal) : Real)))) P :=
      (integrable_const (1 : Real)).mono' hmeas.aestronglyMeasurable
        (Filter.Eventually.of_forall fun w => by
          rw [Real.norm_eq_abs]
          split_ifs with h
          · simp
          · rw [abs_of_nonneg (Real.exp_nonneg _)]
            rw [Real.exp_le_one_iff]; apply neg_nonpos.mpr; positivity)
    calc (∫ w, (if T k 1 w = ⊤ then (0 : Real) else
        Real.exp (-(((T k 1 w).untopD 0 : NNReal) : Real))) ∂P)
        ≤ ∫ _ : Omega, (1 : Real) ∂P :=
          integral_mono hDint1 (integrable_const (1 : Real)) (fun w => by
            split_ifs with h
            · exact zero_le_one
            · rw [Real.exp_le_one_iff]; apply neg_nonpos.mpr; positivity)
      _ = 1 := by simp
  have hKnn : 0 ≤ (∑' i, (c k : Real) *
      (∫ w, (((if T k i w = ⊤ then (0 : Real) else
        Real.exp (-(((T k i w).untopD 0 : NNReal) : Real))))^2) ∂P)) := by
    apply tsum_nonneg
    intro i
    apply mul_nonneg _ (integral_nonneg fun w => by positivity)
    exact_mod_cast (hc k).le
  have hq := hDle1
  calc (∫ w, (((c k : Real) * ∑' i, (if T k i w = ⊤ then (0 : Real) else
      Real.exp (-(((T k i w).untopD 0 : NNReal) : Real))))^2) ∂P)
      ≤ (1 + (∫ w, (if T k 1 w = ⊤ then (0 : Real) else
        Real.exp (-(((T k 1 w).untopD 0 : NNReal) : Real))) ∂P)) *
        (∑' i, (c k : Real) * (∫ w, (((if T k i w = ⊤ then (0 : Real) else
          Real.exp (-(((T k i w).untopD 0 : NNReal) : Real))))^2) ∂P)) := hInf
    _ ≤ 2 * (∑' i, (c k : Real) * (∫ w, (((if T k i w = ⊤ then (0 : Real) else
        Real.exp (-(((T k i w).untopD 0 : NNReal) : Real))))^2) ∂P)) := by
        have : (1 + (∫ w, (if T k 1 w = ⊤ then (0 : Real) else
          Real.exp (-(((T k 1 w).untopD 0 : NNReal) : Real))) ∂P)) ≤ 2 := by linarith
        exact mul_le_mul_of_nonneg_right this hKnn
