-- Prove2me | solution 1 for Mata2024.Bridges.lowerRegularNotCompoundPoisson
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:41:57.424919+00:00
-- url     : https://prove2.me/submissions/1c188c5e-9174-4829-a969-819f3fb3eafc

import Theorems.hex_f4.hex_8a.Thm_Mata2024_Bridges_equalMeshNegativeGridCoverage
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Noba2021
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (hReg : ∀ᵐ ω ∂P, firstBelow M.X 0 ω = 0) :
    ¬ Kyprianou.Ch06.IsCompoundPoissonProcess P M.X := by
  intro hCP
  rcases hCP with hZero | ⟨r,N,Y,hr,hmN,hmY,hPo,hX,_,_,hInc,_,_⟩
  · have H : ∀ᵐ ω ∂P, False := by
      filter_upwards [hReg,hZero] with ω ho hz
      have e : firstBelow M.X 0 ω = ⊤ := by
        unfold firstBelow
        rw [show {t : WithTop ℝ≥0 | ∃ s : ℝ≥0, 0 < s ∧ M.X s ω < 0 ∧ t = (s : WithTop ℝ≥0)} = ∅ by simp [hz],
          sInf_empty]
      rw [ho] at e
      exact WithTop.zero_ne_top e
    have Hzero : P = 0 := by simpa using H
    have hp : P univ = 1 := measure_univ
    simp [Hzero] at hp
  · let T := 1/(2*r)
    have hT : 0 < T := by dsimp [T]; positivity
    let B (m : ℕ) : Set Ω := {ω | ∃ k : Fin (2^m+1),
      M.X ((k.val:ℝ≥0)*(T/(2:ℝ≥0)^m)) ω < 0}
    have hOn : (⨆ m,P (B m)) = 1 :=
      (Mata2024.Bridges.equalMeshNegativeGridCoverage M hReg T hT).2.2
    have H₀ : P {ω | N 0 ω ≠ 0} = 0 := by
      have hm : MeasurableSet {ω | N 0 ω = 0} := measurableSet_eq_fun (hmN 0) measurable_const
      have H := hPo 0 0
      rw [mul_zero,poissonMeasure_singleton] at H
      simp only [NNReal.coe_zero,neg_zero,Real.exp_zero,pow_zero,mul_one,Nat.factorial_zero,
        Nat.cast_one,div_one,ENNReal.ofReal_one] at H
      exact (prob_compl_eq_zero_iff hm).mpr H
    have hJump (s δ : ℝ≥0) : P {ω | N (s+δ) ω-N s ω ≠ 0} ≤ (r*δ:ℝ≥0∞) := by
      have hm : MeasurableSet {ω | N (s+δ) ω-N s ω = 0} :=
        measurableSet_eq_fun ((hmN (s+δ)).sub (hmN s)) measurable_const
      have H := hInc s δ 0
      rw [poissonMeasure_singleton] at H
      simp only [pow_zero,mul_one,Nat.factorial_zero,Nat.cast_one,div_one] at H
      change P ({ω | N (s+δ) ω-N s ω = 0}ᶜ) ≤ _
      rw [prob_compl_eq_one_sub hm,H]
      apply tsub_le_iff_right.mpr
      have Hreal : 1 ≤ (r:ℝ)*(δ:ℝ)+Real.exp (-((r:ℝ)*(δ:ℝ))) := by
        linarith [Real.add_one_le_exp (-((r:ℝ)*(δ:ℝ)))]
      have H' := ENNReal.ofReal_le_ofReal Hreal
      rw [ENNReal.ofReal_add (mul_nonneg r.coe_nonneg δ.coe_nonneg) (Real.exp_nonneg _)] at H'
      simpa [ENNReal.ofReal_mul r.coe_nonneg,ENNReal.ofReal_coe_nnreal] using H'
    have hB (m : ℕ) : P (B m) ≤ (r*T:ℝ≥0∞) := by
      let n := 2^m
      let δ := T/(2:ℝ≥0)^m
      let C (k : Fin n) : Set Ω := {ω |
        N ((((k.val+1:ℕ):ℝ≥0))*δ) ω-N ((k.val:ℝ≥0)*δ) ω ≠ 0}
      have hA : P (B m) ≤ P ({ω | N 0 ω ≠ 0} ∪ ⋃ k, C k) := by
        apply measure_mono_ae
        filter_upwards [hX] with ω ho hB
        by_contra hn
        have hN0 : N 0 ω = 0 := by
          by_contra h
          exact hn (Or.inl h)
        have hL (k : ℕ) (hk : k≤n) : N ((k:ℝ≥0)*δ) ω = 0 := by
          induction k with
          | zero => simp [hN0]
          | succ k ih =>
            have h' := ih (Nat.le_of_succ_le hk)
            have hk' : k<n := hk
            have hz : N ((((k+1:ℕ):ℝ≥0))*δ) ω-N ((k:ℝ≥0)*δ) ω = 0 := by
              by_contra h
              exact hn (Or.inr (mem_iUnion.mpr ⟨⟨k,hk'⟩,h⟩))
            omega
        obtain ⟨k,hk⟩ := hB
        change M.X ((k.val:ℝ≥0)*δ) ω < 0 at hk
        rw [ho,hL k.val (Nat.le_of_lt_succ k.isLt)] at hk
        simpa using hk
      refine hA.trans ((measure_union_le _ _).trans ?_)
      rw [H₀,zero_add]
      have hb₀ : (∑ k : Fin n,P (C k)) ≤ ∑ _ : Fin n,(r*δ:ℝ≥0∞) := by
        apply Finset.sum_le_sum
        intro k _
        have he : (((k.val+1:ℕ):ℝ≥0))*δ = (k.val:ℝ≥0)*δ+δ := by simp [Nat.cast_succ,add_mul]
        simpa only [C,he] using hJump ((k.val:ℝ≥0)*δ) δ
      refine (measure_iUnion_fintype_le P C).trans (hb₀.trans ?_)
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,n,δ]
      rw [show ((2^m:ℕ):ℝ≥0∞) = (2:ℝ≥0∞)^m by norm_cast]
      have e : (r:ℝ≥0∞)*((T:ℝ≥0∞)/(2:ℝ≥0∞)^m)*(2:ℝ≥0∞)^m = (r:ℝ≥0∞)*(T:ℝ≥0∞) := by
        rw [mul_assoc,ENNReal.div_mul_cancel] <;> simp
      simpa [mul_assoc,mul_left_comm,mul_comm,ENNReal.coe_div] using e.le
    have he₀ : ((r*T:ℝ≥0):ℝ) = 1/2 := by
      dsimp [T]
      push_cast
      field_simp [show (r:ℝ) ≠ 0 from by exact_mod_cast hr.ne']
    have he : (r*T:ℝ≥0∞) = ENNReal.ofReal (1/2) := by
      change ((r*T:ℝ≥0):ℝ≥0∞) = _
      rw [← ENNReal.ofReal_coe_nnreal,he₀]
    have h := iSup_le hB
    rw [hOn,he,← ENNReal.ofReal_one,ENNReal.ofReal_le_ofReal_iff (by norm_num)] at h
    linarith
