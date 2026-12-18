-- Prove2me | solution 1 for NoLowDegTest.lemma_3_4
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:59:48.375804+00:00
-- url     : https://prove2.me/submissions/6618859f-1212-4f5f-b527-ca5b418595fd

import Mathlib
import Definitions.hex_97.hex_e8.Def_NoLowDegTest_Basic
import Theorems.hex_d1.hex_21.Thm_NoLowDegTest_lemma_2_3

set_option autoImplicit false

open Matrix ComplexOrder

open NoLowDegTest

namespace P2M_lemma_3_4

lemma errorProb_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] (q t : ℕ) (x : ι → ZMod q) :
    0 ≤ errorProb q t x := by
  unfold errorProb; positivity

lemma synProb_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] {q k : ℕ}
    (G : Matrix (Fin k) ι (ZMod q)) (t : ℕ) (s : Fin k → ZMod q) : 0 ≤ synProb G t s := by
  unfold synProb; positivity

/-- Summing the error law over a syndrome class gives the syndrome law. -/
lemma sum_fiber_errorProb {ι : Type*} [Fintype ι] [DecidableEq ι] {q k : ℕ} [NeZero q]
    (G : Matrix (Fin k) ι (ZMod q)) (t : ℕ) (s : Fin k → ZMod q) :
    ∑ x, (if G *ᵥ x = s then errorProb q t x else 0) = synProb G t s := by
  classical
  unfold errorProb synProb
  rw [← Finset.sum_filter, ← Finset.sum_div]
  congr 1
  norm_cast
  have h := Finset.card_eq_sum_card_fiberwise
    (f := fun a : Fin t → ι => (errVec a : ι → ZMod q))
    (s := Finset.univ.filter (fun a : Fin t → ι => G *ᵥ (errVec a : ι → ZMod q) = s))
    (t := Finset.univ.filter (fun x => G *ᵥ x = s))
    (by
      intro a ha
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ha ⊢
      exact ha)
  rw [h]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hx' : G *ᵥ x = s := (Finset.mem_filter.mp hx).2
  congr 1
  ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro ha
    exact ⟨by rw [ha]; exact hx', ha⟩
  · intro ha
    exact ha.2

/-- The syndrome law is a probability distribution. -/
lemma sum_synProb {ι : Type*} [Fintype ι] [DecidableEq ι] {q k : ℕ} [NeZero q]
    (G : Matrix (Fin k) ι (ZMod q)) (t : ℕ) (hN : ((Fintype.card ι : ℝ)) ^ t ≠ 0) :
    ∑ s, synProb G t s = 1 := by
  classical
  unfold synProb
  rw [← Finset.sum_div, div_eq_one_iff_eq hN]
  have h := Finset.card_eq_sum_card_fiberwise
    (f := fun a : Fin t → ι => G *ᵥ (errVec a : ι → ZMod q))
    (s := Finset.univ) (t := Finset.univ) (by intro a _; simp)
  have h2 : (Finset.univ : Finset (Fin t → ι)).card = Fintype.card ι ^ t := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
  rw [h2] at h
  exact_mod_cast h.symm

/-- `C^⊥ = ker G` for a matrix `G` whose rows span `C`. -/
lemma mem_dual_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {q k : ℕ}
    (C : Submodule (ZMod q) (ι → ZMod q)) (G : Matrix (Fin k) ι (ZMod q))
    (hG : IsGenMatrix G C) (v : ι → ZMod q) : v ∈ dualCode C ↔ G *ᵥ v = 0 := by
  constructor
  · intro hv
    funext i
    have hGi : G i ∈ C := by
      rw [← hG]; exact Submodule.subset_span ⟨i, rfl⟩
    simp only [Pi.zero_apply]
    exact hv (G i) hGi
  · intro hv c hc
    rw [← hG] at hc
    induction hc using Submodule.span_induction with
    | mem x hx =>
        obtain ⟨i, rfl⟩ := hx
        exact congrFun hv i
    | zero => simp
    | add x y _ _ hx hy => rw [add_dotProduct, hx, hy, add_zero]
    | smul a x _ hx => rw [smul_dotProduct, hx, smul_zero]

end P2M_lemma_3_4

open P2M_lemma_3_4

/-- Lemma 3.4, arXiv:2608.00265v1, p. 12: for a linear code `C` (generator matrix `G`, `S` and `E_s`
as in Lemma 3.3), `E_{s∼S}[ν(E_s)] ≤ √(1 − p^t_decode(C^⊥)²)`. -/
theorem solution {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℕ} [Fact q.Prime]
    (C : Submodule (ZMod q) (ι → ZMod q)) (k : ℕ) (G : Matrix (Fin k) ι (ZMod q))
    (hG : IsGenMatrix G C) (t : ℕ) :
    (∑ s : Fin k → ZMod q,
        if 0 < synProb G t s then synProb G t s * nu (condLaw G t s) else 0) ≤
      Real.sqrt (1 - pDecode t (dualCode C) ^ 2) := by
  classical
  -- degenerate case: no index sequences, every probability vanishes
  by_cases hN : ((Fintype.card ι : ℝ)) ^ t = 0
  · have hP0 : ∀ s, synProb G t s = 0 := by
      intro s; unfold synProb; rw [hN, div_zero]
    have h0 : (∑ s : Fin k → ZMod q,
        if 0 < synProb G t s then synProb G t s * nu (condLaw G t s) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro s _
      rw [if_neg (by rw [hP0 s]; exact lt_irrefl 0)]
    rw [h0]
    exact Real.sqrt_nonneg _
  set V := dualCode C with hVdef
  set T := Finset.univ.filter (fun s : Fin k → ZMod q => 0 < synProb G t s) with hT
  have hPsum : ∑ s, synProb G t s = 1 := sum_synProb G t hN
  have hPT : ∑ s ∈ T, synProb G t s = 1 := by
    rw [hT, Finset.sum_filter, ← hPsum]
    refine Finset.sum_congr rfl fun s _ => ?_
    split_ifs with h
    · rfl
    · exact (le_antisymm (not_lt.mp h) (synProb_nonneg G t s)).symm
  set w : (Fin k → ZMod q) → ℝ := fun s => ∑ x, condLaw G t s x ^ 2 with hw
  -- the conditional laws
  have hcond0 : ∀ s x, 0 ≤ condLaw G t s x := by
    intro s x
    unfold condLaw
    apply div_nonneg _ (synProb_nonneg G t s)
    split_ifs
    · exact errorProb_nonneg q t x
    · exact le_refl 0
  have hcond1 : ∀ s ∈ T, ∑ x, condLaw G t s x = 1 := by
    intro s hs
    have hs' : 0 < synProb G t s := (Finset.mem_filter.mp hs).2
    unfold condLaw
    rw [← Finset.sum_div, sum_fiber_errorProb, div_self hs'.ne']
  have hw1 : ∀ s ∈ T, w s ≤ 1 := by
    intro s hs
    have hle : ∀ x, condLaw G t s x ≤ 1 := by
      intro x
      rw [← hcond1 s hs]
      exact Finset.single_le_sum (fun y _ => hcond0 s y) (Finset.mem_univ x)
    calc w s = ∑ x, condLaw G t s x ^ 2 := rfl
      _ ≤ ∑ x, condLaw G t s x := by
          refine Finset.sum_le_sum fun x _ => ?_
          have h0 := hcond0 s x
          have h1 := hle x
          nlinarith
      _ = 1 := hcond1 s hs
  -- Step 1: Lemma 2.3 on every conditional law
  have hstep1 : (∑ s : Fin k → ZMod q,
      if 0 < synProb G t s then synProb G t s * nu (condLaw G t s) else 0) ≤
      ∑ s ∈ T, synProb G t s * Real.sqrt (1 - w s) := by
    rw [hT, ← Finset.sum_filter]
    apply Finset.sum_le_sum
    intro s hs
    apply mul_le_mul_of_nonneg_left _ (synProb_nonneg G t s)
    exact lemma_2_3 (condLaw G t s) (hcond0 s) (hcond1 s hs)
  -- Step 2: concavity of the square root (Cauchy–Schwarz)
  have hstep2 : ∑ s ∈ T, synProb G t s * Real.sqrt (1 - w s) ≤
      Real.sqrt (1 - ∑ s ∈ T, synProb G t s * w s) := by
    calc ∑ s ∈ T, synProb G t s * Real.sqrt (1 - w s)
        = ∑ s ∈ T, Real.sqrt (synProb G t s) *
            (Real.sqrt (synProb G t s) * Real.sqrt (1 - w s)) := by
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [← mul_assoc, Real.mul_self_sqrt (synProb_nonneg G t s)]
      _ ≤ Real.sqrt (∑ s ∈ T, Real.sqrt (synProb G t s) ^ 2) *
            Real.sqrt (∑ s ∈ T, (Real.sqrt (synProb G t s) * Real.sqrt (1 - w s)) ^ 2) :=
          Real.sum_mul_le_sqrt_mul_sqrt _ _ _
      _ = Real.sqrt (1 - ∑ s ∈ T, synProb G t s * w s) := by
          have e1 : ∑ s ∈ T, Real.sqrt (synProb G t s) ^ 2 = 1 := by
            rw [← hPT]
            exact Finset.sum_congr rfl fun s _ => Real.sq_sqrt (synProb_nonneg G t s)
          have e2 : ∑ s ∈ T, (Real.sqrt (synProb G t s) * Real.sqrt (1 - w s)) ^ 2 =
              1 - ∑ s ∈ T, synProb G t s * w s := by
            have e3 : ∑ s ∈ T, (Real.sqrt (synProb G t s) * Real.sqrt (1 - w s)) ^ 2 =
                ∑ s ∈ T, (synProb G t s - synProb G t s * w s) := by
              refine Finset.sum_congr rfl fun s hs => ?_
              rw [mul_pow, Real.sq_sqrt (synProb_nonneg G t s),
                Real.sq_sqrt (by linarith [hw1 s hs])]
              ring
            rw [e3, Finset.sum_sub_distrib, hPT]
          rw [e1, e2, Real.sqrt_one, one_mul]
  -- Step 3: the MAP success probability
  set m : (Fin k → ZMod q) → ℝ :=
    fun s => ⨆ y : {y : ι → ZMod q // G *ᵥ y = s}, errorProb q t (y : ι → ZMod q) with hm
  have hm1 : ∀ y, errorProb q t y ≤ m (G *ᵥ y) := by
    intro y
    exact le_ciSup (f := fun y : {y' : ι → ZMod q // G *ᵥ y' = G *ᵥ y} =>
      errorProb q t (y : ι → ZMod q)) (Set.finite_range _).bddAbove ⟨y, rfl⟩
  have hm0 : ∀ s, 0 ≤ m s := fun s => Real.iSup_nonneg (fun y => errorProb_nonneg q t _)
  have hm2 : ∀ s, m s ^ 2 ≤ ∑ x, (if G *ᵥ x = s then errorProb q t x ^ 2 else 0) ∧
      m s ≤ synProb G t s := by
    intro s
    by_cases hne : Nonempty {y : ι → ZMod q // G *ᵥ y = s}
    · obtain ⟨y₀, hy₀⟩ := exists_eq_ciSup_of_finite
        (f := fun y : {y : ι → ZMod q // G *ᵥ y = s} => errorProb q t (y : ι → ZMod q))
      have hmy : m s = errorProb q t (y₀ : ι → ZMod q) := hy₀.symm
      constructor
      · rw [hmy]
        have := Finset.single_le_sum (f := fun x => if G *ᵥ x = s then errorProb q t x ^ 2 else 0)
          (fun x _ => by
            split_ifs
            · positivity
            · exact le_refl 0) (Finset.mem_univ (y₀ : ι → ZMod q))
        simpa [y₀.2] using this
      · rw [hmy, ← sum_fiber_errorProb]
        have := Finset.single_le_sum (f := fun x => if G *ᵥ x = s then errorProb q t x else 0)
          (fun x _ => by
            split_ifs
            · exact errorProb_nonneg q t x
            · exact le_refl 0) (Finset.mem_univ (y₀ : ι → ZMod q))
        simpa [y₀.2] using this
    · have : IsEmpty {y : ι → ZMod q // G *ᵥ y = s} := not_nonempty_iff.mp hne
      have hms : m s = 0 := Real.iSup_of_isEmpty _
      rw [hms]
      constructor
      · rw [sq, mul_zero]
        exact Finset.sum_nonneg fun x _ => by
          split_ifs
          · positivity
          · exact le_refl 0
      · exact synProb_nonneg G t s
  have hVpos : (0 : ℝ) < Nat.card V := by
    have : 0 < Nat.card V := Nat.card_pos (α := V)
    exact_mod_cast this
  have hcardF : ∀ s, ((Finset.univ.filter (fun y : ι → ZMod q => G *ᵥ y = s)).card : ℝ) ≤
      (Nat.card V : ℝ) := by
    intro s
    by_cases hne : ∃ y₀, G *ᵥ y₀ = s
    · obtain ⟨y₀, hy₀⟩ := hne
      have hle : (Finset.univ.filter (fun y : ι → ZMod q => G *ᵥ y = s)).card ≤
          (Finset.univ.filter (fun v : ι → ZMod q => v ∈ V)).card := by
        apply Finset.card_le_card_of_injOn (fun y => y - y₀)
        · intro y hy
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hy ⊢
          rw [hVdef, mem_dual_iff C G hG, Matrix.mulVec_sub, hy, hy₀, sub_self]
        · intro y₁ _ y₂ _ h
          simpa using h
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      exact_mod_cast hle
    · push Not at hne
      have h0 : Finset.univ.filter (fun y : ι → ZMod q => G *ᵥ y = s) = ∅ := by
        ext y
        simp [hne y]
      rw [h0, Finset.card_empty, Nat.cast_zero]
      exact hVpos.le
  have hdec_le : pDecode t V ≤ ∑ s, m s := by
    unfold pDecode
    calc ∑ x : ι → ZMod q, (⨆ v : V, errorProb q t (x + (v : ι → ZMod q))) / (Nat.card V : ℝ)
        ≤ ∑ x : ι → ZMod q, m (G *ᵥ x) / (Nat.card V : ℝ) := by
          refine Finset.sum_le_sum fun x _ => ?_
          apply div_le_div_of_nonneg_right _ hVpos.le
          have : Nonempty V := ⟨0⟩
          apply ciSup_le
          intro v
          have hv : G *ᵥ (v : ι → ZMod q) = 0 := (mem_dual_iff C G hG v).mp v.2
          have := hm1 (x + (v : ι → ZMod q))
          rwa [Matrix.mulVec_add, hv, add_zero] at this
      _ = (∑ s, ((Finset.univ.filter (fun y : ι → ZMod q => G *ᵥ y = s)).card : ℝ) * m s) /
            (Nat.card V : ℝ) := by
          rw [← Finset.sum_div]
          congr 1
          rw [← Finset.sum_fiberwise' Finset.univ (fun x : ι → ZMod q => G *ᵥ x) m]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (∑ s, (Nat.card V : ℝ) * m s) / (Nat.card V : ℝ) := by
          apply div_le_div_of_nonneg_right _ hVpos.le
          exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_right (hcardF s) (hm0 s)
      _ = ∑ s, m s := by
          rw [← Finset.mul_sum, mul_div_cancel_left₀ _ hVpos.ne']
  have hdec_nonneg : 0 ≤ pDecode t V := by
    unfold pDecode
    exact Finset.sum_nonneg fun x _ =>
      div_nonneg (Real.iSup_nonneg fun v => errorProb_nonneg q t _) hVpos.le
  have hmT : ∑ s, m s = ∑ s ∈ T, m s := by
    rw [hT, Finset.sum_filter]
    refine Finset.sum_congr rfl fun s _ => ?_
    split_ifs with h
    · rfl
    · have hP0 : synProb G t s = 0 := le_antisymm (not_lt.mp h) (synProb_nonneg G t s)
      exact le_antisymm (by linarith [(hm2 s).2]) (hm0 s)
  have hstep3 : pDecode t V ^ 2 ≤ ∑ s ∈ T, synProb G t s * w s := by
    have h1 : pDecode t V ^ 2 ≤ (∑ s ∈ T, m s) ^ 2 := by
      rw [← hmT]
      exact pow_le_pow_left₀ hdec_nonneg hdec_le 2
    have h2 : (∑ s ∈ T, m s) ^ 2 ≤ ∑ s ∈ T, m s ^ 2 / synProb G t s := by
      have := Finset.sq_sum_div_le_sum_sq_div T m
        (g := fun s => synProb G t s) (fun s hs => (Finset.mem_filter.mp hs).2)
      rwa [hPT, div_one] at this
    have h3 : ∑ s ∈ T, m s ^ 2 / synProb G t s ≤ ∑ s ∈ T, synProb G t s * w s := by
      refine Finset.sum_le_sum fun s hs => ?_
      have hs' : 0 < synProb G t s := (Finset.mem_filter.mp hs).2
      have hPw : synProb G t s * w s =
          (∑ x, (if G *ᵥ x = s then errorProb q t x ^ 2 else 0)) / synProb G t s := by
        rw [hw]
        simp only [condLaw]
        rw [eq_div_iff hs'.ne', Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        split_ifs
        · field_simp
        · simp
      rw [hPw]
      exact div_le_div_of_nonneg_right (hm2 s).1 hs'.le
    linarith
  calc _ ≤ _ := hstep1
    _ ≤ _ := hstep2
    _ ≤ Real.sqrt (1 - pDecode t V ^ 2) := Real.sqrt_le_sqrt (by linarith)
