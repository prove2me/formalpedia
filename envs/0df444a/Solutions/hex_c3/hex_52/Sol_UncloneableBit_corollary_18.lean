-- Prove2me | solution 1 for UncloneableBit.corollary_18
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T10:15:47.159472+00:00
-- url     : https://prove2.me/submissions/6027c109-4380-42d9-a4d8-91d76d2c2c79
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_3c.hex_b6.Def_UncloneableBit_Cloning
import Theorems.hex_1f.hex_1d.Thm_UncloneableBit_theorem_17

set_option autoImplicit false

open Matrix ComplexOrder Kronecker MeasureTheory QAdvFew.PoQOracle.Supplement

open UncloneableBit

namespace W63C18

theorem abit_eq_diagonal (k : ℕ) (x : Fin 2) :
    Abit k x = diagonal (fun p : Fin 2 × Fin k => if p.1 = x then (1 : ℂ) else 0) := by
  ext p q
  simp only [Abit, Matrix.diagonal_apply]
  by_cases hpq : p = q
  · subst hpq
    simp
  · rw [if_neg hpq]
    rw [if_neg]
    rintro ⟨h1, h2, h3⟩
    exact hpq (Prod.ext (h1.trans h2.symm) h3)

theorem sigma_conj_trace (k : ℕ) (hk : 1 ≤ k) (U : Matrix.unitaryGroup (Fin 2 × Fin k) ℂ)
    (x : Fin 2) : ((haarQECM k).σ U x).trace = 1 := by
  show ((U : Matrix _ _ ℂ) * sigma k x * star (U : Matrix _ _ ℂ)).trace = 1
  rw [Matrix.trace_mul_cycle]
  have hu : star (U : Matrix (Fin 2 × Fin k) (Fin 2 × Fin k) ℂ) * (U : Matrix _ _ ℂ) = 1 := by
    have h := U.2
    rw [Matrix.mem_unitaryGroup_iff'] at h
    exact h
  rw [hu, Matrix.one_mul, sigma, Matrix.trace_smul, abit_eq_diagonal, Matrix.trace_diagonal]
  simp only [Fintype.sum_prod_type, smul_eq_mul]
  rw [Fin.sum_univ_two]
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  fin_cases x <;> simp [hk']

/-- The trace map `ρ ↦ Tr(ρ) · 1` onto the one-dimensional register `Fin 1 × Fin 1`. -/
noncomputable def traceMap (A : Type) [Fintype A] : MatrixMap A (Fin 1 × Fin 1) ℂ where
  toFun ρ := ρ.trace • (1 : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℂ)
  map_add' ρ σ := by rw [Matrix.trace_add, add_smul]
  map_smul' c ρ := by rw [Matrix.trace_smul, smul_eq_mul, mul_smul]; rfl

theorem traceMap_apply (A : Type) [Fintype A] (ρ : Matrix A A ℂ) :
    traceMap A ρ = ρ.trace • (1 : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℂ) := rfl

theorem traceMap_isChannel (A : Type) [Fintype A] [DecidableEq A] : IsChannel (traceMap A) := by
  refine ⟨?_, ?_⟩
  · rw [MatrixMap.choi_PSD_iff_CP_map]
    have h : MatrixMap.choi_matrix (traceMap A) = 1 := by
      ext ⟨j₁, i₁⟩ ⟨j₂, i₂⟩
      simp only [MatrixMap.choi_matrix, traceMap_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.trace_single_eq_of_ne, Matrix.one_apply]
      have hj : j₁ = j₂ := Subsingleton.elim _ _
      by_cases hi : i₁ = i₂
      · subst hi
        simp [hj, Matrix.trace_single_eq_same]
      · simp [hi, Matrix.trace, Matrix.single_apply]
    rw [h]
    exact Matrix.PosSemidef.one
  · intro ρ
    rw [traceMap_apply, Matrix.trace_smul, Matrix.trace_one]
    simp

/-- Both parties answer `0`: Bob and Charlie hold one-dimensional registers. -/
noncomputable def trivialAttack (k : ℕ) : CloningAttack (haarQECM k) (Fin 1) (Fin 1) where
  Bm := fun _ x => if x = 0 then 1 else 0
  Cm := fun _ x => if x = 0 then 1 else 0
  Φ := traceMap (Fin 2 × Fin k)
  povmB := fun _ => by
    refine ⟨fun x => ?_, ?_⟩
    · dsimp only
      split_ifs
      · exact Matrix.PosSemidef.one
      · exact Matrix.PosSemidef.zero
    · simp
  povmC := fun _ => by
    refine ⟨fun x => ?_, ?_⟩
    · dsimp only
      split_ifs
      · exact Matrix.PosSemidef.one
      · exact Matrix.PosSemidef.zero
    · simp
  measB := fun _ _ _ => measurable_const
  measC := fun _ _ _ => measurable_const
  channel := traceMap_isChannel _

theorem successProb_trivial (k : ℕ) (hk : 1 ≤ k) : successProb (trivialAttack k) = 1 / 2 := by
  unfold successProb
  have hpt : ∀ U : Matrix.unitaryGroup (Fin 2 × Fin k) ℂ,
      (1 / (Fintype.card (Fin 2) : ℝ)) * ∑ x, (((trivialAttack k).Bm U x ⊗ₖ (trivialAttack k).Cm U x)
        * (trivialAttack k).Φ ((haarQECM k).σ U x)).trace.re = 1 / 2 := by
    intro U
    rw [Fin.sum_univ_two, Fintype.card_fin]
    simp only [trivialAttack, traceMap_apply, if_pos, Fin.one_eq_zero_iff, OfNat.ofNat_ne_zero,
      if_false]
    rw [sigma_conj_trace k hk U 0]
    simp [Matrix.trace_one]
  simp_rw [hpt]
  have : IsProbabilityMeasure (haarQECM k).μ := instProbHaarU (Fin 2 × Fin k)
  simp

end W63C18

open W63C18 in
/-- Corollary 18, arXiv:2603.08916v2, p. 16. -/
theorem solution :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∀ n : ℕ, 1 ≤ n →
      |cloningValue (haarQECM (2 ^ (n - 1))) - 1 / 2| ≤ C * Real.exp (-(κ * n)) := by
  obtain ⟨C₀, h17⟩ := theorem_17
  refine ⟨max C₀ 1, Real.log 2 / 8, lt_of_lt_of_le one_pos (le_max_right _ _),
    by positivity, fun n hn => ?_⟩
  set k := 2 ^ (n - 1) with hk_def
  have hk : 1 ≤ k := Nat.one_le_two_pow
  have h2k : ((2 * k : ℕ) : ℝ) = 2 ^ n := by
    rw [hk_def]
    push_cast
    rw [← pow_succ']
    congr 1
    omega
  have hx : ((2 * k : ℕ) : ℝ) ^ (-(1 / 8 : ℝ)) = Real.exp (-(Real.log 2 / 8 * n)) := by
    rw [h2k, Real.rpow_def_of_pos (by positivity), Real.log_pow]
    congr 1
    ring
  set S := {p : ℝ | ∃ (b c : ℕ) (att : CloningAttack (haarQECM k) (Fin b) (Fin c)),
    successProb att = p} with hS
  have hmem : (1 / 2 : ℝ) ∈ S := ⟨1, 1, trivialAttack k, successProb_trivial k hk⟩
  have hub : ∀ p ∈ S, p ≤ 1 / 2 + C₀ * ((2 * k : ℕ) : ℝ) ^ (-(1 / 8 : ℝ)) := by
    rintro _ ⟨b, c, att, rfl⟩
    exact h17 k hk b c att
  have hupper : cloningValue (haarQECM k) ≤ 1 / 2 + C₀ * ((2 * k : ℕ) : ℝ) ^ (-(1 / 8 : ℝ)) :=
    csSup_le ⟨_, hmem⟩ hub
  have hlower : (1 / 2 : ℝ) ≤ cloningValue (haarQECM k) := le_csSup ⟨_, hub⟩ hmem
  rw [hx] at hupper
  have hexp : 0 < Real.exp (-(Real.log 2 / 8 * n)) := Real.exp_pos _
  have hC : C₀ * Real.exp (-(Real.log 2 / 8 * n)) ≤ max C₀ 1 * Real.exp (-(Real.log 2 / 8 * n)) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) hexp.le
  have hC1 : 0 ≤ max C₀ 1 * Real.exp (-(Real.log 2 / 8 * n)) :=
    mul_nonneg (le_trans zero_le_one (le_max_right _ _)) hexp.le
  rw [abs_le]
  constructor <;> linarith
