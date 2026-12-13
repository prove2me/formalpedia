-- Prove2me | solution 1 for CoherentZThreshold.eq_144
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-13T12:36:25.714095+00:00
-- url     : https://prove2.me/submissions/56d21c9d-aa11-423b-a043-8bff91f7f506

import Mathlib
import Definitions.hex_49.hex_85.Def_CoherentZThreshold_Polymer

open Matrix Filter Topology

theorem solution {N : ℕ} (h : CoherentZThreshold.F2Vec N → ℂ) :
    HasSum (fun m : ℕ => CoherentZThreshold.fourierOneNorm h ^ (m + 1) / ((m + 1).factorial : ℝ))
        (Real.exp (CoherentZThreshold.fourierOneNorm h) - 1) ∧
      CoherentZThreshold.fourierOneNorm (fun x => Complex.exp (h x) - 1) ≤ Real.exp (CoherentZThreshold.fourierOneNorm h) - 1 := by
  classical
  have sgn_add : ∀ a b : ZMod 2, CoherentZThreshold.sgn (a + b) = CoherentZThreshold.sgn a * CoherentZThreshold.sgn b := by
    have h2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    intro a b
    rcases h2 a with rfl | rfl <;> rcases h2 b with rfl | rfl <;> simp [CoherentZThreshold.sgn, h11, h10]
  have char_add : ∀ ξ η y : CoherentZThreshold.F2Vec N, CoherentZThreshold.character (ξ + η) y = CoherentZThreshold.character ξ y * CoherentZThreshold.character η y := by
    intro ξ η y; unfold CoherentZThreshold.character; rw [add_dotProduct, sgn_add]
  have char_add2 : ∀ ξ y z : CoherentZThreshold.F2Vec N, CoherentZThreshold.character ξ (y + z) = CoherentZThreshold.character ξ y * CoherentZThreshold.character ξ z := by
    intro ξ y z; unfold CoherentZThreshold.character; rw [dotProduct_add, sgn_add]
  have char_comm : ∀ ξ y : CoherentZThreshold.F2Vec N, CoherentZThreshold.character ξ y = CoherentZThreshold.character y ξ := by
    intro ξ y; unfold CoherentZThreshold.character; rw [dotProduct_comm]
  have orth : ∀ a : CoherentZThreshold.F2Vec N, ∑ y : CoherentZThreshold.F2Vec N, CoherentZThreshold.character a y = if a = 0 then (2:ℂ) ^ N else 0 := by
    intro a
    by_cases ha : a = 0
    · subst ha
      simp [CoherentZThreshold.character, CoherentZThreshold.sgn, dotProduct]
    · rw [if_neg ha]
      obtain ⟨j, hj⟩ : ∃ j, a j ≠ 0 := by
        by_contra hc; push Not at hc; exact ha (funext hc)
      have hj1 : a j = 1 := by
        have : ∀ t : ZMod 2, t ≠ 0 → t = 1 := by decide
        exact this _ hj
      have key : ∀ y, CoherentZThreshold.character a (y + Pi.single j 1) = - CoherentZThreshold.character a y := by
        intro y
        rw [char_add2]
        have : CoherentZThreshold.character a (Pi.single j 1) = -1 := by
          unfold CoherentZThreshold.character CoherentZThreshold.sgn
          rw [dotProduct_single, hj1]; simp
        rw [this]; ring
      have hs : ∑ y : CoherentZThreshold.F2Vec N, CoherentZThreshold.character a y = ∑ y : CoherentZThreshold.F2Vec N, CoherentZThreshold.character a (y + Pi.single j 1) :=
        (Fintype.sum_equiv (Equiv.addRight (Pi.single j 1)) _ _ (fun y => rfl)).symm
      simp_rw [key, Finset.sum_neg_distrib] at hs
      have : (2:ℂ) * ∑ y : CoherentZThreshold.F2Vec N, CoherentZThreshold.character a y = 0 := by linear_combination hs
      simpa using this
  have four_char : ∀ a ξ : CoherentZThreshold.F2Vec N, CoherentZThreshold.fourier (CoherentZThreshold.character a) ξ = if ξ = a then 1 else 0 := by
    intro a ξ
    have : ∀ y, CoherentZThreshold.character ξ y * CoherentZThreshold.character a y = CoherentZThreshold.character (ξ + a) y := fun y => (char_add _ _ _).symm
    unfold CoherentZThreshold.fourier
    simp_rw [this]
    rw [orth]
    have e : (ξ + a = 0) ↔ ξ = a := by
      constructor
      · intro h0
        funext i
        have := congrFun h0 i
        simp at this
        have h2 : ∀ s t : ZMod 2, s + t = 0 → s = t := by decide
        exact h2 _ _ this
      · intro h0; subst h0; funext i; simp; exact (by decide : ∀ s : ZMod 2, s + s = 0) _
    by_cases hξ : ξ = a
    · rw [if_pos (e.2 hξ), if_pos hξ]
      have : (2:ℂ)^N ≠ 0 := pow_ne_zero _ two_ne_zero
      field_simp
    · rw [if_neg (fun h' => hξ (e.1 h')), if_neg hξ]; simp
  have inv : ∀ f : CoherentZThreshold.F2Vec N → ℂ, ∀ x, f x = ∑ ξ, CoherentZThreshold.fourier f ξ * CoherentZThreshold.character ξ x := by
    intro f x
    unfold CoherentZThreshold.fourier
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    have : ∀ y : CoherentZThreshold.F2Vec N, ∑ ξ : CoherentZThreshold.F2Vec N, ((2:ℂ) ^ N)⁻¹ * (CoherentZThreshold.character ξ y * f y) * CoherentZThreshold.character ξ x
        = ((2:ℂ) ^ N)⁻¹ * f y * (if y + x = 0 then (2:ℂ)^N else 0) := by
      intro y
      rw [← orth (y + x)]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ξ _ => ?_
      rw [char_add, ← char_comm ξ y, ← char_comm ξ x]; ring
    simp_rw [this]
    have e : ∀ y : CoherentZThreshold.F2Vec N, (y + x = 0) ↔ y = x := by
      intro y
      constructor
      · intro h0
        funext i
        have := congrFun h0 i
        simp at this
        have h2 : ∀ s t : ZMod 2, s + t = 0 → s = t := by decide
        exact h2 _ _ this
      · intro h0; subst h0; funext i; simp; exact (by decide : ∀ s : ZMod 2, s + s = 0) _
    simp_rw [e]
    have : (2:ℂ)^N ≠ 0 := pow_ne_zero _ two_ne_zero
    simp [Finset.sum_ite_eq', this]
    field_simp
  -- submultiplicativity
  have mul_le : ∀ f g : CoherentZThreshold.F2Vec N → ℂ,
      CoherentZThreshold.fourierOneNorm (fun x => f x * g x) ≤ CoherentZThreshold.fourierOneNorm f * CoherentZThreshold.fourierOneNorm g := by
    intro f g
    have hprod : ∀ x, f x * g x = ∑ p : CoherentZThreshold.F2Vec N × CoherentZThreshold.F2Vec N,
        (CoherentZThreshold.fourier f p.1 * CoherentZThreshold.fourier g p.2) * CoherentZThreshold.character (p.1 + p.2) x := by
      intro x
      rw [inv f x, inv g x, Fintype.sum_prod_type, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [char_add]; ring
    have hf : ∀ ξ, CoherentZThreshold.fourier (fun x => f x * g x) ξ = ∑ p : CoherentZThreshold.F2Vec N × CoherentZThreshold.F2Vec N,
        (CoherentZThreshold.fourier f p.1 * CoherentZThreshold.fourier g p.2) * (if ξ = p.1 + p.2 then 1 else 0) := by
      intro ξ
      have : CoherentZThreshold.fourier (fun x => f x * g x) ξ = CoherentZThreshold.fourier (fun x => ∑ p : CoherentZThreshold.F2Vec N × CoherentZThreshold.F2Vec N,
        (CoherentZThreshold.fourier f p.1 * CoherentZThreshold.fourier g p.2) * CoherentZThreshold.character (p.1 + p.2) x) ξ := by
        congr 1; funext x; exact hprod x
      rw [this]
      have lin : ∀ (c : CoherentZThreshold.F2Vec N × CoherentZThreshold.F2Vec N → ℂ) (φ : CoherentZThreshold.F2Vec N × CoherentZThreshold.F2Vec N → CoherentZThreshold.F2Vec N → ℂ),
          CoherentZThreshold.fourier (fun x => ∑ p, c p * φ p x) ξ = ∑ p, c p * CoherentZThreshold.fourier (φ p) ξ := by
        intro c φ
        unfold CoherentZThreshold.fourier
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => ?_
        refine Finset.sum_congr rfl fun y _ => ?_
        ring
      rw [lin]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [four_char]
    unfold CoherentZThreshold.fourierOneNorm
    calc ∑ ξ, ‖CoherentZThreshold.fourier (fun x => f x * g x) ξ‖
        ≤ ∑ ξ, ∑ p : CoherentZThreshold.F2Vec N × CoherentZThreshold.F2Vec N, ‖CoherentZThreshold.fourier f p.1‖ * ‖CoherentZThreshold.fourier g p.2‖ * (if ξ = p.1 + p.2 then 1 else 0) := by
          refine Finset.sum_le_sum fun ξ _ => ?_
          rw [hf]
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
          rw [norm_mul, norm_mul]
          split_ifs <;> simp
      _ = ∑ p : CoherentZThreshold.F2Vec N × CoherentZThreshold.F2Vec N, ‖CoherentZThreshold.fourier f p.1‖ * ‖CoherentZThreshold.fourier g p.2‖ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [← Finset.mul_sum]; simp
      _ = _ := by
          rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  have pow_le : ∀ m : ℕ, CoherentZThreshold.fourierOneNorm (fun x => h x ^ (m+1)) ≤ CoherentZThreshold.fourierOneNorm h ^ (m+1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      calc CoherentZThreshold.fourierOneNorm (fun x => h x ^ (m+1+1))
          = CoherentZThreshold.fourierOneNorm (fun x => h x ^ (m+1) * h x) := by congr 1
        _ ≤ CoherentZThreshold.fourierOneNorm (fun x => h x ^ (m+1)) * CoherentZThreshold.fourierOneNorm h := mul_le _ _
        _ ≤ CoherentZThreshold.fourierOneNorm h ^ (m+1) * CoherentZThreshold.fourierOneNorm h :=
            mul_le_mul_of_nonneg_right ih (Finset.sum_nonneg fun _ _ => norm_nonneg _)
        _ = _ := by ring
  set a := CoherentZThreshold.fourierOneNorm h with ha
  have hs : HasSum (fun m : ℕ => a ^ (m + 1) / ((m + 1).factorial : ℝ)) (Real.exp a - 1) := by
    have := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) a
    rw [Real.exp_eq_exp_ℝ]
    have h1 := (hasSum_nat_add_iff' 1).2 this
    simpa using h1
  refine ⟨hs, ?_⟩
  -- pointwise series
  have hpt : ∀ x, HasSum (fun m : ℕ => h x ^ (m+1) / ((m+1).factorial : ℂ)) (Complex.exp (h x) - 1) := by
    intro x
    have := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℂ) (h x)
    rw [Complex.exp_eq_exp_ℂ]
    have h1 := (hasSum_nat_add_iff' 1).2 this
    simpa using h1
  set F : ℕ → CoherentZThreshold.F2Vec N → ℂ := fun m x => h x ^ (m+1) / ((m+1).factorial : ℂ) with hF
  have hfs : ∀ ξ, HasSum (fun m => CoherentZThreshold.fourier (F m) ξ) (CoherentZThreshold.fourier (fun x => Complex.exp (h x) - 1) ξ) := by
    intro ξ
    unfold CoherentZThreshold.fourier
    refine (HasSum.mul_left _ ?_)
    have : ∀ y, HasSum (fun m => CoherentZThreshold.character ξ y * F m y) (CoherentZThreshold.character ξ y * (Complex.exp (h y) - 1)) :=
      fun y => (hpt y).mul_left _
    exact hasSum_sum (fun y _ => this y)
  have hnb : ∀ m ξ, ‖CoherentZThreshold.fourier (F m) ξ‖ ≤ ∑ η, ‖CoherentZThreshold.fourier (F m) η‖ :=
    fun m ξ => Finset.single_le_sum (f := fun η => ‖CoherentZThreshold.fourier (F m) η‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ ξ)
  have hN : ∀ m, CoherentZThreshold.fourierOneNorm (F m) ≤ a ^ (m+1) / ((m+1).factorial : ℝ) := by
    intro m
    have hfac : (0:ℝ) < ((m+1).factorial : ℝ) := by positivity
    have : F m = fun x => ((((m+1).factorial : ℂ))⁻¹) * h x ^ (m+1) := by
      funext x; simp only [hF]; rw [div_eq_inv_mul]
    have e : CoherentZThreshold.fourierOneNorm (F m) = (((m+1).factorial : ℝ))⁻¹ * CoherentZThreshold.fourierOneNorm (fun x => h x ^ (m+1)) := by
      rw [this]; unfold CoherentZThreshold.fourierOneNorm CoherentZThreshold.fourier
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ξ _ => ?_
      have : ∀ y, CoherentZThreshold.character ξ y * (((m+1).factorial : ℂ)⁻¹ * h y ^ (m+1)) = ((m+1).factorial : ℂ)⁻¹ * (CoherentZThreshold.character ξ y * h y ^ (m+1)) := fun y => by ring
      simp_rw [this, ← Finset.mul_sum]
      rw [show ((2:ℂ)^N)⁻¹ * (((m+1).factorial : ℂ)⁻¹ * ∑ y, CoherentZThreshold.character ξ y * h y ^ (m+1)) = ((m+1).factorial : ℂ)⁻¹ * (((2:ℂ)^N)⁻¹ * ∑ y, CoherentZThreshold.character ξ y * h y ^ (m+1)) by ring]
      rw [norm_mul, norm_inv]; simp
    rw [e, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (pow_le m) (by positivity)
  have hsumm : ∀ ξ, Summable (fun m => ‖CoherentZThreshold.fourier (F m) ξ‖) := by
    intro ξ
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => (hnb m ξ).trans (hN m)) hs.summable
  unfold CoherentZThreshold.fourierOneNorm
  calc ∑ ξ, ‖CoherentZThreshold.fourier (fun x => Complex.exp (h x) - 1) ξ‖
      ≤ ∑ ξ, ∑' m, ‖CoherentZThreshold.fourier (F m) ξ‖ := by
        refine Finset.sum_le_sum fun ξ _ => ?_
        rw [← (hfs ξ).tsum_eq]
        exact norm_tsum_le_tsum_norm (hsumm ξ)
    _ = ∑' m, ∑ ξ, ‖CoherentZThreshold.fourier (F m) ξ‖ := (Summable.tsum_finsetSum (fun ξ _ => hsumm ξ)).symm
    _ ≤ ∑' m, a ^ (m+1) / ((m+1).factorial : ℝ) := by
        refine Summable.tsum_le_tsum (fun m => hN m) ?_ hs.summable
        exact summable_sum (fun ξ _ => hsumm ξ)
    _ = _ := hs.tsum_eq
