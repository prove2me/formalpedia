-- Prove2me | solution 1 for ExactEmbezzlement.corollary_4_10
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T23:27:09.580387+00:00
-- url     : https://prove2.me/submissions/fb70f6f0-0af1-4939-97c6-e31fdb4d746c
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_22.hex_7a.Def_ExactEmbezzlement_Protocol
import Definitions.hex_03.hex_1c.Def_ExactEmbezzlement_Support
import Definitions.hex_db.hex_34.Def_ExactEmbezzlement_Types
import Definitions.hex_7a.hex_10.Def_ExactEmbezzlement_Classification
import Theorems.hex_8a.hex_bf.Thm_ExactEmbezzlement_theorem_4_9

set_option autoImplicit false
open scoped InnerProductSpace

namespace C410Aux

open ExactEmbezzlement

lemma alpha_lt_one {d : ℕ} (φ : SchmidtState d) (i : Fin d) : φ.α i < 1 := by
  have hd := φ.two_le
  obtain ⟨j, hj⟩ : ∃ j : Fin d, j ≠ i := by
    by_cases h : (i : ℕ) = 0
    · exact ⟨⟨1, by omega⟩, fun h' => by rw [← h'] at h; simp at h⟩
    · exact ⟨⟨0, by omega⟩, fun h' => by rw [← h'] at h; simp at h⟩
  have hsub : ({i, j} : Finset (Fin d)) ⊆ Finset.univ := Finset.subset_univ _
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => sq_nonneg (φ.α k))
  rw [Finset.sum_pair (Ne.symm hj), φ.sum_sq] at hle
  have hj2 : 0 < φ.α j ^ 2 := by have := φ.pos j; positivity
  have hi2 : φ.α i ^ 2 < 1 := by linarith
  have hi0 := φ.pos i
  nlinarith

lemma log_neg {d : ℕ} (φ : SchmidtState d) (i : Fin d) : Real.log (φ.α i) < 0 :=
  Real.log_neg (φ.pos i) (alpha_lt_one φ i)

lemma exp_zmul (c : ℝ) (k : ℤ) : Real.exp (k * c) = Real.exp c ^ k := by
  rw [← Real.rpow_intCast, ← Real.exp_mul, mul_comm]

lemma sq_eq_exp {d : ℕ} (φ : SchmidtState d) (i : Fin d) : φ.α i ^ 2 = Real.exp (2 * Real.log (φ.α i)) := by
  rw [show 2 * Real.log (φ.α i) = ((2 : ℕ) : ℝ) * Real.log (φ.α i) by norm_num, Real.exp_nat_mul,
    Real.exp_log (φ.pos i)]

/-- A two-sided geometric sequence is closed in `(0, ∞)`. -/
lemma mem_of_closure_zpow (a : ℝ) (ha : 1 < a) (x : ℝ) (hx : 0 < x)
    (hc : x ∈ closure {y : ℝ | ∃ j : ℤ, y = a ^ j}) : ∃ j : ℤ, x = a ^ j := by
  obtain ⟨n, hn1, hn2⟩ := exists_mem_Ioc_zpow hx ha
  by_cases heq : x = a ^ (n + 1)
  · exact ⟨n + 1, heq⟩
  · exfalso
    have hlt : x < a ^ (n + 1) := lt_of_le_of_ne hn2 heq
    set ε := min (x - a ^ n) (a ^ (n + 1) - x) with hε
    have hεpos : 0 < ε := lt_min (by linarith) (by linarith)
    obtain ⟨y, ⟨j, rfl⟩, hy⟩ := Metric.mem_closure_iff.mp hc ε hεpos
    rw [Real.dist_eq] at hy
    by_cases hj : j ≤ n
    · have : a ^ j ≤ a ^ n := zpow_le_zpow_right₀ ha.le hj
      have h1 : ε ≤ x - a ^ n := min_le_left _ _
      have := abs_lt.mp hy
      linarith
    · have : a ^ (n + 1) ≤ a ^ j := zpow_le_zpow_right₀ ha.le (by omega)
      have h1 : ε ≤ a ^ (n + 1) - x := min_le_right _ _
      have := abs_lt.mp hy
      linarith

lemma countable_case {d : ℕ} (φ : SchmidtState d)
    (h : ∀ i j, ∃ q : ℚ, Real.log (φ.α i) / Real.log (φ.α j) = q) : (Gphi φ).Countable := by
  have hd := φ.two_le
  set i0 : Fin d := ⟨0, by omega⟩
  set a0 := Real.log (φ.α i0) with ha0
  have ha0neg : a0 < 0 := log_neg φ i0
  choose q hq using fun j => h j i0
  set D : ℕ := ∏ j, (q j).den with hD
  have hDpos : 0 < D := Finset.prod_pos (fun j _ => (q j).den_pos)
  -- integers `z j = D * q j`
  have hz : ∀ j, ∃ z : ℤ, (D : ℚ) * q j = z := by
    intro j
    have hdvd : (q j).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
    obtain ⟨c, hc⟩ := hdvd
    refine ⟨c * (q j).num, ?_⟩
    rw [hc]
    push_cast
    rw [mul_comm ((q j).den : ℚ) c, mul_assoc, mul_comm ((q j).den : ℚ), Rat.mul_den_eq_num]
  choose z hz using hz
  have hlog : ∀ j, Real.log (φ.α j) = (z j : ℝ) * (a0 / D) := by
    intro j
    have h1 : Real.log (φ.α j) = (q j : ℝ) * a0 := by
      have := hq j
      field_simp at this
      rw [← this]
      exact (div_mul_cancel₀ _ ha0neg.ne).symm
    have h2 : ((z j : ℚ) : ℝ) = (D : ℝ) * (q j : ℝ) := by
      rw [← hz j]; push_cast; ring
    have hD0 : (D : ℝ) ≠ 0 := by exact_mod_cast hDpos.ne'
    rw [h1]
    have h3 : (z j : ℝ) = (D : ℝ) * (q j : ℝ) := by exact_mod_cast h2
    rw [h3]
    field_simp
  set b := Real.exp (-(2 * (a0 / D))) with hb
  have hb1 : 1 < b := by
    rw [hb]
    have : a0 / D < 0 := div_neg_of_neg_of_pos ha0neg (by exact_mod_cast hDpos)
    have h2 : 0 < -(2 * (a0 / D)) := by linarith
    calc (1 : ℝ) = Real.exp 0 := Real.exp_zero.symm
      _ < _ := Real.exp_lt_exp.mpr h2
  have hsub : {x : ℝ | ∃ n : Fin d → ℤ, x = ∏ j, (φ.α j ^ 2) ^ (n j)} ⊆ {y : ℝ | ∃ j : ℤ, y = b ^ j} := by
    rintro x ⟨n, rfl⟩
    refine ⟨-(∑ j, n j * z j), ?_⟩
    have hj : ∀ j, (φ.α j ^ 2) ^ (n j) = Real.exp (((n j * z j : ℤ) : ℝ) * (2 * (a0 / D))) := by
      intro j
      rw [sq_eq_exp, hlog j, ← exp_zmul]
      congr 1
      push_cast
      ring
    rw [Finset.prod_congr rfl (fun j _ => hj j), ← Real.exp_sum, hb, ← exp_zmul]
    congr 1
    push_cast
    rw [neg_mul_neg, Finset.sum_mul]
  have hG : Gphi φ ⊆ Set.range (fun j : ℤ => b ^ j) := by
    rintro x ⟨hx0, hxc⟩
    obtain ⟨j, hj⟩ := mem_of_closure_zpow b hb1 x hx0 (closure_mono hsub hxc)
    exact ⟨j, hj.symm⟩
  exact (Set.countable_range _).mono hG

lemma uncountable_case {d : ℕ} (φ : SchmidtState d)
    (h : ∃ i j, ∀ q : ℚ, Real.log (φ.α i) / Real.log (φ.α j) ≠ q) : ¬ (Gphi φ).Countable := by
  obtain ⟨i, j, hij⟩ := h
  set u := Real.log (φ.α i) with hu
  set v := Real.log (φ.α j) with hv
  have hu0 : u ≠ 0 := (log_neg φ i).ne
  have hv0 : v ≠ 0 := (log_neg φ j).ne
  have hne : i ≠ j := by
    intro h; subst h; exact hij 1 (by rw [Rat.cast_one, hv, ← hu, div_self hu0])
  set Γ := AddSubgroup.closure ({2 * u, 2 * v} : Set ℝ) with hΓ
  have hdense : Dense (Γ : Set ℝ) := by
    rcases AddSubgroup.dense_or_cyclic Γ with hd | ⟨c, hc⟩
    · exact hd
    · exfalso
      have h1 : 2 * u ∈ Γ := AddSubgroup.subset_closure (by simp)
      have h2 : 2 * v ∈ Γ := AddSubgroup.subset_closure (by simp)
      rw [hc, AddSubgroup.mem_closure_singleton] at h1 h2
      obtain ⟨m, hm⟩ := h1
      obtain ⟨m', hm'⟩ := h2
      have hm'0 : (m' : ℝ) ≠ 0 := by
        intro h0; rw [zsmul_eq_mul, h0, zero_mul] at hm'; exact hv0 (by linarith)
      apply hij ((m : ℚ) / m')
      rw [zsmul_eq_mul] at hm hm'
      push_cast
      rw [div_eq_div_iff hv0 hm'0]
      have hu' : u = m * c / 2 := by linarith
      have hv' : v = m' * c / 2 := by linarith
      rw [hu', hv']
      ring
  -- every positive number is in the closure of the generated products
  have hsub : Real.exp '' (Γ : Set ℝ) ⊆ {x : ℝ | ∃ n : Fin d → ℤ, x = ∏ k, (φ.α k ^ 2) ^ (n k)} := by
    rintro _ ⟨g, hg, rfl⟩
    obtain ⟨m, n, rfl⟩ := AddSubgroup.mem_closure_pair.mp hg
    refine ⟨Pi.single i m + Pi.single j n, ?_⟩
    have hprod : ∏ k, (φ.α k ^ 2) ^ ((Pi.single i m + Pi.single j n : Fin d → ℤ) k) =
        (φ.α i ^ 2) ^ m * (φ.α j ^ 2) ^ n := by
      have hpos : ∀ k, φ.α k ^ 2 ≠ 0 := fun k => by have := φ.pos k; positivity
      simp only [Pi.add_apply]
      rw [Finset.prod_congr rfl (fun k _ => zpow_add₀ (hpos k) _ _), Finset.prod_mul_distrib]
      congr 1
      · rw [Finset.prod_eq_single i]
        · simp
        · intro k _ hk; simp [Pi.single_apply, hk]
        · simp
      · rw [Finset.prod_eq_single j]
        · simp
        · intro k _ hk; simp [Pi.single_apply, hk]
        · simp
    rw [hprod, sq_eq_exp, sq_eq_exp, ← hu, ← hv, ← exp_zmul, ← exp_zmul, ← Real.exp_add]
    congr 1
    rw [zsmul_eq_mul, zsmul_eq_mul]
  have hIoi : Set.Ioi (0 : ℝ) ⊆ Gphi φ := by
    intro x hx
    refine ⟨hx, ?_⟩
    have hlog : Real.log x ∈ closure (Γ : Set ℝ) := by rw [hdense.closure_eq]; trivial
    have := image_closure_subset_closure_image Real.continuous_exp ⟨Real.log x, hlog, rfl⟩
    rw [Real.exp_log hx] at this
    exact closure_mono hsub this
  intro hc
  have h0 := (hc.mono hIoi).measure_zero MeasureTheory.volume
  rw [Real.volume_Ioi] at h0
  exact ENNReal.top_ne_zero h0

end C410Aux

open C410Aux ExactEmbezzlement in
theorem solution {d : ℕ} (φ : SchmidtState d) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H)
    (R : BlockMat d H) (ψ : H) (hR : IsMonopartite M φ R ψ) :
    ((∀ i j, ∃ q : ℚ, Real.log (φ.α i) / Real.log (φ.α j) = q) →
      ∃ lam ∈ Set.Ioo (0 : ℝ) 1,
        IsTypeIIIlam (compressSet (qSubspace (colAlg φ R) ψ) (colAlg φ R)) lam) ∧
    ((∃ i j, ∀ q : ℚ, Real.log (φ.α i) / Real.log (φ.α j) ≠ q) →
      IsTypeIIIlam (compressSet (qSubspace (colAlg φ R) ψ) (colAlg φ R)) 1) := by
  have h49 := theorem_4_9 φ M R ψ hR
  refine ⟨fun hrat => ?_, fun hirr => (h49.2 (uncountable_case φ hirr)).2.2.2.2⟩
  have hc := countable_case φ hrat
  obtain ⟨hgr, _, _, _, _, htype⟩ := h49.1 hc
  exact ⟨_, hgr.1.2, htype⟩
