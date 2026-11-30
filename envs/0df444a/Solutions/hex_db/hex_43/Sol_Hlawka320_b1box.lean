-- Prove2me | solution 1 for Hlawka320.b1box
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T18:18:00.023486+00:00
-- url     : https://prove2.me/submissions/0abaf1f5-e46e-4d4b-b17f-cea40d7f9095

import Theorems.hex_a5.hex_33.Thm_Hlawka320_b1r56p0
import Theorems.hex_df.hex_96.Thm_Hlawka320_b1r56p1
import Theorems.hex_cc.hex_f0.Thm_Hlawka320_b1r56p2
import Theorems.hex_74.hex_06.Thm_Hlawka320_b1r6
import Theorems.hex_07.hex_7b.Thm_Hlawka320_b1r56p4
import Theorems.hex_88.hex_80.Thm_Hlawka320_b1r56p5
import Theorems.hex_79.hex_26.Thm_Hlawka320_b1r56p6
import Theorems.hex_19.hex_c6.Thm_Hlawka320_b1r56p7
import Theorems.hex_58.hex_6e.Thm_Hlawka320_b1r56p8
import Theorems.hex_c7.hex_00.Thm_Hlawka320_b1r16
import Theorems.hex_51.hex_3f.Thm_Hlawka320_b1r56p10
import Theorems.hex_20.hex_f1.Thm_Hlawka320_b1r56p11
import Theorems.hex_33.hex_6b.Thm_Hlawka320_b1r56p12
import Theorems.hex_44.hex_13.Thm_Hlawka320_b1r56p13
import Theorems.hex_c7.hex_05.Thm_Hlawka320_b1r56p14
import Theorems.hex_06.hex_e3.Thm_Hlawka320_b1r56p15
import Theorems.hex_49.hex_f5.Thm_Hlawka320_b1r56p16
import Theorems.hex_2b.hex_9d.Thm_Hlawka320_b1r56p17
import Theorems.hex_f5.hex_f0.Thm_Hlawka320_b1r56p18
import Theorems.hex_d4.hex_a9.Thm_Hlawka320_b1r56p19
import Theorems.hex_74.hex_fa.Thm_Hlawka320_b1r28
import Theorems.hex_55.hex_e8.Thm_Hlawka320_b1r56p21
import Theorems.hex_03.hex_96.Thm_Hlawka320_b1r56p22
import Theorems.hex_29.hex_7a.Thm_Hlawka320_b1r56p23
import Theorems.hex_1d.hex_20.Thm_Hlawka320_b1r56p24
import Theorems.hex_d8.hex_e4.Thm_Hlawka320_b1r56p25
import Theorems.hex_0b.hex_93.Thm_Hlawka320_b1r56p26
import Theorems.hex_83.hex_a2.Thm_Hlawka320_b1r56p27
import Theorems.hex_5d.hex_fe.Thm_Hlawka320_b1r40
import Theorems.hex_f0.hex_c9.Thm_Hlawka320_b1r56p29
import Theorems.hex_7b.hex_01.Thm_Hlawka320_b1r56p30
import Theorems.hex_71.hex_ca.Thm_Hlawka320_b1r56p31
import Theorems.hex_05.hex_18.Thm_Hlawka320_b1r56p32
import Theorems.hex_96.hex_d0.Thm_Hlawka320_b1r56p33
import Theorems.hex_e9.hex_74.Thm_Hlawka320_b1r56p34
import Theorems.hex_8e.hex_15.Thm_Hlawka320_b1r56p35
import Theorems.hex_21.hex_bc.Thm_Hlawka320_b1r56p36
import Theorems.hex_17.hex_00.Thm_Hlawka320_b1r56p37
import Theorems.hex_57.hex_be.Thm_Hlawka320_b1r57
import Theorems.hex_47.hex_7d.Thm_Hlawka320_b1r56p39
import Theorems.hex_a4.hex_82.Thm_Hlawka320_b1r56p40
import Theorems.hex_3f.hex_a0.Thm_Hlawka320_b1r56p41
import Theorems.hex_4d.hex_ef.Thm_Hlawka320_b1r56p42
import Theorems.hex_9e.hex_97.Thm_Hlawka320_b1r56p43
import Theorems.hex_e2.hex_4c.Thm_Hlawka320_b1r56p44
import Theorems.hex_aa.hex_21.Thm_Hlawka320_b1r70
import Theorems.hex_2b.hex_ae.Thm_Hlawka320_b1r56p46
import Theorems.hex_f0.hex_9f.Thm_Hlawka320_b1r56p47
import Theorems.hex_27.hex_4e.Thm_Hlawka320_b1r56p48
import Theorems.hex_7b.hex_18.Thm_Hlawka320_b1r56p49
import Theorems.hex_fe.hex_9a.Thm_Hlawka320_b1r56p50
import Theorems.hex_22.hex_05.Thm_Hlawka320_b1r79
import Theorems.hex_60.hex_25.Thm_Hlawka320_b1r56p52
import Theorems.hex_97.hex_29.Thm_Hlawka320_b1r56p53
import Theorems.hex_90.hex_4e.Thm_Hlawka320_b1r56p54
import Theorems.hex_71.hex_aa.Thm_Hlawka320_b1r56p55
import Theorems.hex_e1.hex_43.Thm_Hlawka320_b1r56p56
import Theorems.hex_c0.hex_3f.Thm_Hlawka320_b1r56p57
import Theorems.hex_cf.hex_e9.Thm_Hlawka320_b1r92
import Theorems.hex_81.hex_a2.Thm_Hlawka320_b1r56p59
import Theorems.hex_90.hex_6e.Thm_Hlawka320_b1r56p60
import Theorems.hex_ca.hex_9b.Thm_Hlawka320_b1r56p61
import Theorems.hex_a1.hex_c5.Thm_Hlawka320_b1r56p62
import Theorems.hex_f1.hex_f8.Thm_Hlawka320_b1r56p63
import Theorems.hex_d9.hex_24.Thm_Hlawka320_b1r56p64
import Theorems.hex_5e.hex_58.Thm_Hlawka320_b1r56p65
import Theorems.hex_db.hex_e7.Thm_Hlawka320_b1r56p66
import Theorems.hex_7f.hex_35.Thm_Hlawka320_b1r56p67
import Theorems.hex_b1.hex_18.Thm_Hlawka320_b1r56p68
import Theorems.hex_a4.hex_53.Thm_Hlawka320_b1r56p69
import Theorems.hex_a8.hex_b0.Thm_Hlawka320_b1r56p70
import Theorems.hex_a9.hex_1e.Thm_Hlawka320_b1r56p71
import Theorems.hex_a9.hex_69.Thm_Hlawka320_b1r56p72
import Theorems.hex_ec.hex_bf.Thm_Hlawka320_b1r56p73
import Theorems.hex_17.hex_69.Thm_Hlawka320_b1r56p74
import Theorems.hex_2a.hex_ee.Thm_Hlawka320_b1r122
import Theorems.hex_01.hex_4c.Thm_Hlawka320_b1r123
import Theorems.hex_89.hex_2f.Thm_Hlawka320_b1r56p77
import Theorems.hex_b2.hex_9f.Thm_Hlawka320_b1r56p78
import Theorems.hex_b4.hex_3c.Thm_Hlawka320_b1r56p79
import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
import Definitions.hex_a5.hex_4e.Def_HlawkaSchatten_DiagonalConstruction_Coordinates
import Definitions.hex_db.hex_77.Def_HlawkaSchatten_DiagonalConstruction_Normalization
import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
import Definitions.hex_f1.hex_3a.Def_HlawkaSchatten_GapComparison
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact
import Theorems.hex_d2.hex_15.Thm_HlawkaSchatten_DiagonalConstruction_antitoneOn_scalarEnvelope
import Theorems.hex_5c.hex_ab.Thm_HlawkaSchatten_DiagonalConstruction_exists_normalized_failure
import Theorems.hex_6c.hex_a4.Thm_HlawkaSchatten_DiagonalConstruction_normalized_pair_sum_le
import Theorems.hex_6f.hex_78.Thm_HlawkaSchatten_DiagonalCutoff21_complex_least_of_real_three
import Theorems.hex_0e.hex_e0.Thm_HlawkaSchatten_DiagonalCutoff4_cutoff4
import Theorems.hex_42.hex_3b.Thm_HlawkaSchatten_DiagonalCutoff4_distinct_chart_positive
import Theorems.hex_86.hex_23.Thm_HlawkaSchatten_DiagonalCutoff4_nonnegative_of_split_curvature_margins
import Theorems.hex_04.hex_dc.Thm_HlawkaSchatten_DiagonalCutoff4_ordered_main_injective
import Theorems.hex_52.hex_67.Thm_HlawkaSchatten_DiagonalCutoff4_ordered_majorant
import Theorems.hex_cc.hex_9e.Thm_HlawkaSchatten_DiagonalCutoff4_positive_chart_ratio
import Theorems.hex_bc.hex_c2.Thm_HlawkaSchatten_DiagonalCutoff6_signed_majorant

set_option Elab.async false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
section

/- Portions adapted from the accepted Prove2Me proofs e2a20870, 936285f6, 5be64096 and 80c17568 (Apache-2.0). -/
/- Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa,
bwdaugherty and Yuxuan Xu. All new numerical implications are checked below. -/
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false
namespace HlawkaSchatten.DiagonalConstruction

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]

/-- The coordinate `p`-norm is nonnegative. -/
theorem lpNorm_nonneg (p : ℝ) (x : ι → E) : 0 ≤ lpNorm p x :=
  Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _

/-- The coordinate `p`-norm agrees with the `PiLp` norm. -/
theorem lpNorm_eq_piLp {p : ℝ} (hp : 0 < p) (x : ι → E) :
    lpNorm p x = ‖WithLp.toLp (ENNReal.ofReal p) x‖ := by
  rw [PiLp.norm_eq_sum (by simpa only [ENNReal.toReal_ofReal hp.le] using hp)]
  simp [lpNorm, ENNReal.toReal_ofReal hp.le]

/-- The `p`-norm of zero is zero. -/
@[simp]
theorem lpNorm_zero {p : ℝ} (hp : 0 < p) : lpNorm p (0 : ι → E) = 0 := by
  simp [lpNorm, hp.ne']

/-- The `p`-norm is invariant under negation. -/
@[simp]
theorem lpNorm_neg (p : ℝ) (x : ι → E) : lpNorm p (-x) = lpNorm p x := by
  simp [lpNorm]

/-- Minkowski's inequality for the coordinate `p`-norm. -/
theorem lpNorm_add {p : ℝ} (hp : 1 ≤ p) (x y : ι → E) :
    lpNorm p (x + y) ≤ lpNorm p x + lpNorm p y := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  let : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  simpa only [lpNorm_eq_piLp hp0, ← WithLp.toLp_add] using
    norm_add_le (WithLp.toLp (ENNReal.ofReal p) x) (WithLp.toLp (ENNReal.ofReal p) y)

/-- Each coordinate norm is at most the `p`-norm. -/
theorem norm_apply_le_lpNorm {p : ℝ} (hp : 1 ≤ p) (x : ι → E) (i : ι) :
    ‖x i‖ ≤ lpNorm p x := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  let : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  rw [lpNorm_eq_piLp hp0]
  exact PiLp.norm_apply_le (WithLp.toLp (ENNReal.ofReal p) x) i

/-- Raising the `p`-norm to the `p`-th power recovers the sum of `p`-th powers. -/
theorem lpNorm_rpow {p : ℝ} (hp : 0 < p) (x : ι → E) :
    lpNorm p x ^ p = ∑ i, ‖x i‖ ^ p := by
  unfold lpNorm
  rw [← Real.rpow_mul (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
  rw [one_div_mul_cancel hp.ne', Real.rpow_one]

/-- The `p`-norm vanishes iff the vector is zero. -/
theorem lpNorm_eq_zero_iff {p : ℝ} (hp : 0 < p) (x : ι → E) :
    lpNorm p x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have hs : (∑ i, ‖x i‖ ^ p) = 0 := by
      rw [← lpNorm_rpow hp x, h, Real.zero_rpow hp.ne']
    have hi := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i (_ : i ∈ Finset.univ) ↦ Real.rpow_nonneg (norm_nonneg (x i)) p)).mp hs
    funext i
    exact norm_eq_zero.mp ((Real.rpow_eq_zero (norm_nonneg (x i)) hp.ne').mp
      (hi i (Finset.mem_univ i)))
  · rintro rfl
    exact lpNorm_zero hp

/-- A nonzero vector has strictly positive `p`-norm. -/
theorem lpNorm_pos {p : ℝ} (hp : 0 < p) {x : ι → E} (hx : x ≠ 0) :
    0 < lpNorm p x :=
  lt_of_le_of_ne (lpNorm_nonneg p x) (Ne.symm ((lpNorm_eq_zero_iff hp x).not.mpr hx))

/-- The `p`-norm of a constant vector. -/
theorem lpNorm_const {p : ℝ} (hp : 0 < p) (x : E) :
    lpNorm p (fun _ : ι ↦ x) = (Fintype.card ι : ℝ) ^ (1 / p) * ‖x‖ := by
  unfold lpNorm
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [Real.mul_rpow (Nat.cast_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _),
    ← Real.rpow_mul (norm_nonneg x), mul_one_div_cancel hp.ne', Real.rpow_one]

/-- The `p`-norm scales homogeneously. -/
theorem lpNorm_smul [NormedSpace ℝ E] {p : ℝ} (hp : 0 < p)
    (c : ℝ) (x : ι → E) : lpNorm p (c • x) = |c| * lpNorm p x := by
  unfold lpNorm
  simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs,
    Real.mul_rpow (abs_nonneg c) (norm_nonneg _), ← Finset.mul_sum]
  rw [Real.mul_rpow (Real.rpow_nonneg (abs_nonneg c) _)
    (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg (x i)) _),
    ← Real.rpow_mul (abs_nonneg c), mul_one_div_cancel hp.ne', Real.rpow_one]

/-- The coordinate `p`-norm is convex for `p ≥ 1`. -/
theorem convexOn_lpNorm [NormedSpace ℝ E] {p : ℝ} (hp : 1 ≤ p) :
    ConvexOn ℝ Set.univ (lpNorm p : (ι → E) → ℝ) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb _
  have hp0 := zero_lt_one.trans_le hp
  simpa only [lpNorm_smul hp0, abs_of_nonneg ha, abs_of_nonneg hb, smul_eq_mul]
    using lpNorm_add hp (a • x) (b • y)

/-- The coordinate `p`-norm is continuous. -/
theorem continuous_lpNorm {p : ℝ} (hp : 0 < p) :
    Continuous (lpNorm p : (ι → E) → ℝ) := by
  exact (continuous_finsetSum _ fun i _ ↦
    (continuous_apply i).norm.rpow_const (fun _ ↦ Or.inr hp.le)).rpow_const
      (fun _ ↦ Or.inr (one_div_nonneg.mpr hp.le))

/-- The `p`-norm is at most `n^(1/p) * M` when each coordinate norm is at most `M`. -/
theorem lpNorm_le_card_root_mul {p M : ℝ} (hp : 0 < p) (hM : 0 ≤ M)
    (x : ι → E) (hx : ∀ i, ‖x i‖ ≤ M) :
    lpNorm p x ≤ (Fintype.card ι : ℝ) ^ (1 / p) * M := by
  have hsum : (∑ i, ‖x i‖ ^ p) ≤ (Fintype.card ι : ℝ) * M ^ p := by
    calc
      _ ≤ ∑ _ : ι, M ^ p :=
        Finset.sum_le_sum fun i _ ↦ Real.rpow_le_rpow (norm_nonneg _) (hx i) hp.le
      _ = _ := by simp
  have h := Real.rpow_le_rpow
    (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg (x i)) p)
    hsum (one_div_nonneg.mpr hp.le)
  rw [Real.mul_rpow (Nat.cast_nonneg _) (Real.rpow_nonneg hM _),
    ← Real.rpow_mul hM, mul_one_div_cancel hp.ne', Real.rpow_one] at h
  exact h

/-- The `p`-norm of real coordinates equals the `p`-norm of their complex embeddings. -/
theorem lpNorm_ofReal (p : ℝ) (x : ι → ℝ) :
    lpNorm p (fun i ↦ (x i : ℂ)) = lpNorm p x := by
  simp [lpNorm]

/-- Appending zero coordinates does not change the `p`-norm. -/
theorem lpNorm_fin_append_zero {p : ℝ} (hp : 0 < p) {n : ℕ}
    (x : Fin n → E) (m : ℕ) :
    lpNorm p (Fin.append x (0 : Fin m → E)) = lpNorm p x := by
  simp [lpNorm, Fin.sum_univ_add, hp.ne']

/-- A Hlawka constant in dimension `n` is also admissible in every lower dimension. -/
theorem hasHlawkaConstant_fin_of_le {p C : ℝ} (hp : 0 < p)
    {m n : ℕ} (hn : m ≤ n)
    (hC : HasHlawkaConstant (lpNorm p : (Fin n → E) → ℝ) C) :
    HasHlawkaConstant (lpNorm p : (Fin m → E) → ℝ) C := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  intro x y z
  have h := hC (Fin.append x (0 : Fin k → E))
    (Fin.append y (0 : Fin k → E)) (Fin.append z (0 : Fin k → E))
  have hadd (u v : Fin m → E) :
      Fin.append u (0 : Fin k → E) + Fin.append v (0 : Fin k → E) =
        Fin.append (u + v) (0 : Fin k → E) := by
    ext i
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i <;> simp
  simpa only [tripleGap, pairGapSum, pairGap, hadd, lpNorm_fin_append_zero hp] using h

/-- A Hlawka constant in dimension `n ≥ 3` is admissible in dimension 3. -/
theorem hasHlawkaConstant_fin_three_of_ge {p C : ℝ} (hp : 0 < p)
    {n : ℕ} (hn : 3 ≤ n)
    (hC : HasHlawkaConstant (lpNorm p : (Fin n → E) → ℝ) C) :
    HasHlawkaConstant (lpNorm p : (Fin 3 → E) → ℝ) C :=
  hasHlawkaConstant_fin_of_le hp hn hC

/-- The `p`-norm is invariant under coordinate permutation. -/
theorem lpNorm_comp_equiv {κ : Type*} [Fintype κ]
    (p : ℝ) (x : κ → E) (e : ι ≃ κ) : lpNorm p (x ∘ e) = lpNorm p x := by
  unfold lpNorm
  congr 1
  exact e.sum_comp (fun i ↦ ‖x i‖ ^ p)

/-- The `p`-norm restricted to a subtype equals the full norm when unsupported entries vanish. -/
theorem lpNorm_subtype {p : ℝ} (hp : 0 < p) (x : ι → E)
    (P : ι → Prop) [DecidablePred P] (hx : ∀ i, ¬P i → x i = 0) :
    lpNorm p (fun i : Subtype P ↦ x i.1) = lpNorm p x := by
  unfold lpNorm
  congr 1
  have hzero : (∑ i : {i : ι // ¬P i}, ‖x i.1‖ ^ p) = 0 := by
    exact Finset.sum_eq_zero fun i _ ↦ by simp [hx i.1 i.2, hp.ne']
  rw [← Fintype.sum_subtype_add_sum_subtype P (fun i ↦ ‖x i‖ ^ p), hzero, add_zero]

/-- A Hlawka constant in dimension 3 lifts to any index type of cardinality at most 3. -/
theorem hasHlawkaConstant_of_card_le_three {p C : ℝ} (hp : 0 < p)
    (hcard : Fintype.card ι ≤ 3)
    (hC : HasHlawkaConstant (lpNorm p : (Fin 3 → E) → ℝ) C) :
    HasHlawkaConstant (lpNorm p : (ι → E) → ℝ) C := by
  let e := (Fintype.equivFin ι).symm
  have hf := hasHlawkaConstant_fin_of_le hp hcard hC
  intro x y z
  have h := hf (x ∘ e) (y ∘ e) (z ∘ e)
  have hadd (u v : ι → E) : u ∘ e + v ∘ e = (u + v) ∘ e := rfl
  simpa only [tripleGap, pairGapSum, pairGap, hadd, lpNorm_comp_equiv] using h

/-- The pair deficit is nonneg for `p ≥ 1` by Minkowski. -/
theorem pairGap_nonneg {p : ℝ} (hp : 1 ≤ p) (x y : ι → E) :
    0 ≤ pairGap (lpNorm p) x y := sub_nonneg.mpr (lpNorm_add hp x y)

/-- The sum of pair deficits is nonneg for `p ≥ 1`. -/
theorem pairGapSum_nonneg {p : ℝ} (hp : 1 ≤ p) (x y z : ι → E) :
    0 ≤ pairGapSum (lpNorm p) x y z :=
  add_nonneg (add_nonneg (pairGap_nonneg hp x y) (pairGap_nonneg hp x z))
    (pairGap_nonneg hp y z)

end HlawkaSchatten.DiagonalConstruction
namespace HlawkaSchatten.DiagonalRealBundle
theorem sum3 (f : Fin 3 → ℝ) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∑ l, f l = f i + f j + f k := by
  rw [Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all <;> ring
theorem lpNorm_eq3 (p : ℝ) (x : Fin 3 → ℝ) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) : lpNorm p x = (|x i| ^ p + |x j| ^ p + |x k| ^ p) ^ (1/p) := by
  unfold lpNorm
  rw [sum3 (fun l ↦ ‖x l‖ ^ p) hij hik hjk]
  simp [Real.norm_eq_abs]
end HlawkaSchatten.DiagonalRealBundle
namespace HlawkaSchatten.DiagonalRealBundle
theorem le_rpow_of_pow_le {x X : ℝ} (hx : 0 ≤ x) (m k : ℕ) (hk : 0 < k)
    (h : X ^ k ≤ x ^ m) : X ≤ x ^ ((m : ℝ) / k) := by
  rcases le_or_gt X 0 with hX | hX
  · exact hX.trans (Real.rpow_nonneg hx _)
  · have e : x ^ ((m : ℝ) / k) = (x ^ m) ^ ((k : ℝ)⁻¹) := by
      rw [div_eq_mul_inv, Real.rpow_mul hx, Real.rpow_natCast]
    rw [e]
    calc X = (X ^ k) ^ ((k : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast hX.le hk.ne').symm
      _ ≤ (x ^ m) ^ ((k : ℝ)⁻¹) := Real.rpow_le_rpow (by positivity) h (by positivity)
theorem rpow_le_of_pow_le {x X : ℝ} (hx : 0 ≤ x) (hX : 0 ≤ X) (m k : ℕ) (hk : 0 < k)
    (h : x ^ m ≤ X ^ k) : x ^ ((m : ℝ) / k) ≤ X := by
  have e : x ^ ((m : ℝ) / k) = (x ^ m) ^ ((k : ℝ)⁻¹) := by
    rw [div_eq_mul_inv, Real.rpow_mul hx, Real.rpow_natCast]
  rw [e]
  calc (x ^ m) ^ ((k : ℝ)⁻¹) ≤ (X ^ k) ^ ((k : ℝ)⁻¹) :=
        Real.rpow_le_rpow (by positivity) h (by positivity)
    _ = X := Real.pow_rpow_inv_natCast hX hk.ne'
end HlawkaSchatten.DiagonalRealBundle

set_option autoImplicit false
namespace HlawkaSchatten.DiagonalCutoff12
open HlawkaSchatten.DiagonalConstruction
open scoped BigOperators

theorem norm_support {ι : Type*} [Fintype ι] {p q : ℝ}
    (hpq : p.HolderConjugate q) (w x : ι → ℝ)
    (hw : (∑ i, |w i| ^ q) ≤ 1) :
    (∑ i, w i*x i) ≤ lpNorm p x := by
  have h := Real.inner_le_Lp_mul_Lq Finset.univ w x hpq.symm
  have hq : 0 ≤ 1/q := hpq.symm.one_div_nonneg
  have hr := Real.rpow_le_rpow
    (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (abs_nonneg (w i)) q) hw hq
  rw [Real.one_rpow] at hr
  have hn := lpNorm_nonneg p x
  have hm := mul_le_mul_of_nonneg_right hr hn
  simpa only [lpNorm, Real.norm_eq_abs, one_mul] using h.trans hm

theorem power12over11_upper {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : x^12 ≤ y^11) : x^(12/11 : ℝ) ≤ y := by
  have hr := Real.rpow_le_rpow (pow_nonneg hx 12) h (by norm_num : (0 : ℝ) ≤ 1/11)
  rw [← Real.rpow_natCast x 12, ← Real.rpow_natCast y 11,
    ← Real.rpow_mul hx, ← Real.rpow_mul hy] at hr
  norm_num at hr ⊢
  exact hr

theorem norm_support12 (w v x : Fin 3 → ℝ)
    (hv : ∀ i, 0 ≤ v i) (hp : ∀ i, |w i|^12 ≤ (v i)^11)
    (hs : (∑ i, v i) ≤ 1) : (∑ i, w i*x i) ≤ lpNorm 12 x := by
  apply norm_support (q := 12/11)
    (Real.holderConjugate_iff.mpr (by norm_num))
  exact (Finset.sum_le_sum fun i _ => power12over11_upper (abs_nonneg _) (hv i) (hp i)).trans hs

theorem power_ratio_upper {x y : ℝ} (m n : ℕ) (hn : 0 < n)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x^m ≤ y^n) :
    x^((m : ℝ)/(n : ℝ)) ≤ y := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hr := Real.rpow_le_rpow (pow_nonneg hx m) h (one_div_nonneg.mpr hn0.le)
  rw [← Real.rpow_natCast x m, ← Real.rpow_natCast y n,
    ← Real.rpow_mul hx, ← Real.rpow_mul hy,
    mul_one_div_cancel hn0.ne', Real.rpow_one] at hr
  simpa only [div_eq_mul_inv, one_div, one_mul] using hr

theorem norm_support_interval {p b : ℝ} (hp : 1 < p) (hb : 1 < b)
    (hpb : p ≤ b) (w x : Fin 3 → ℝ)
    (hw1 : ∀ i, |w i| ≤ 1)
    (hw : (∑ i, |w i|^(b/(b-1))) ≤ 1) :
    (∑ i, w i*x i) ≤ lpNorm p x := by
  have hqp : b/(b-1) ≤ p/(p-1) := by
    apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
    nlinarith
  have hq0 : 0 ≤ b/(b-1) := div_nonneg (by linarith) (by linarith)
  apply norm_support (q := p/(p-1))
    ((Real.holderConjugate_iff_eq_conjExponent hp).mpr rfl)
  apply le_trans _ hw
  exact Finset.sum_le_sum fun i _ => Real.rpow_le_rpow_of_exponent_ge'
    (abs_nonneg _) (hw1 i) hq0 hqp

theorem norm_support_interval_cert {p b : ℝ} (m n : ℕ) (hn : 0 < n)
    (hp : 1 < p) (hb : 1 < b) (hpb : p ≤ b)
    (hconj : b/(b-1) = (m : ℝ)/(n : ℝ))
    (w v x : Fin 3 → ℝ) (hw1 : ∀ i, |w i| ≤ 1) (hv : ∀ i, 0 ≤ v i)
    (hpowers : ∀ i, |w i|^m ≤ (v i)^n) (hs : (∑ i, v i) ≤ 1) :
    (∑ i, w i*x i) ≤ lpNorm p x := by
  apply norm_support_interval hp hb hpb w x hw1
  rw [hconj]
  exact (Finset.sum_le_sum fun i _ =>
    power_ratio_upper m n hn (abs_nonneg _) (hv i) (hpowers i)).trans hs

end HlawkaSchatten.DiagonalCutoff12


set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction
open scoped BigOperators
namespace HlawkaSchatten.DiagonalCutoff6




theorem total_eq (X : Fin 3 → Fin 3 → ℝ) : total X = X 0+X 1+X 2 := by
  simp [total,Fin.sum_univ_three]
theorem pair0 (X : Fin 3 → Fin 3 → ℝ) : pair X 0 = X 1+X 2 := by
  rw [pair,total_eq];abel
theorem pair1 (X : Fin 3 → Fin 3 → ℝ) : pair X 1 = X 0+X 2 := by
  rw [pair,total_eq];abel
theorem pair2 (X : Fin 3 → Fin 3 → ℝ) : pair X 2 = X 0+X 1 := by
  rw [pair,total_eq];abel


theorem oriented_frame {p q k d : ℝ} {X : Fin 3 → Fin 3 → ℝ}
    (h : RelativeOrientedData p q k d X) : Frame p k (3*q) d X := by
  constructor
  · simpa [Fin.sum_univ_three] using h.sum
  · simpa [total_eq] using h.norm_le_total
  · simpa [total_eq] using h.total_one
  · simpa [total_eq] using h.total_cap.le
  · intro i;fin_cases i
    · simpa [pair0] using h.main0
    · simpa [pair1] using h.main1
    · simpa [pair2] using h.main2
  · intro i h';fin_cases i
    · simpa [pair0] using h.max0 h'
    · simpa [pair1] using h.max1 h'
    · simpa [pair2] using h.max2 h'
  · simpa [total_eq,Fin.sum_univ_three,pair0,pair1,pair2] using h.linear_failure

theorem total_relabel (e : Equiv.Perm (Fin 3)) (X : Fin 3 → Fin 3 → ℝ) :
    total (relabel e X) = total X ∘ e := by
  ext h
  simp only [total,Finset.sum_apply,relabel,Function.comp_apply]
  exact Equiv.sum_comp e (fun j => X j (e h))

theorem pair_relabel (e : Equiv.Perm (Fin 3)) (X : Fin 3 → Fin 3 → ℝ) (i : Fin 3) :
    pair (relabel e X) i = pair X (e i) ∘ e := by
  ext h
  simp [pair,total_relabel,relabel]

theorem frame_relabel {p k A d : ℝ} {X : Fin 3 → Fin 3 → ℝ}
    (h : Frame p k A d X) (e : Equiv.Perm (Fin 3)) : Frame p k A d (relabel e X) := by
  have hr (j : Fin 3) : lpNorm p (relabel e X j) = lpNorm p (X (e j)) :=
    lpNorm_comp_equiv p (X (e j)) e
  have ht : lpNorm p (total (relabel e X)) = lpNorm p (total X) := by
    rw [total_relabel,lpNorm_comp_equiv]
  have hp (i : Fin 3) : lpNorm p (pair (relabel e X) i) = lpNorm p (pair X (e i)) := by
    rw [pair_relabel,lpNorm_comp_equiv]
  constructor
  · simp_rw [hr];rw [Equiv.sum_comp e (fun j => lpNorm p (X j))];exact h.sum
  · intro j;rw [hr,ht];exact h.row_total (e j)
  · rw [ht];exact h.total_one
  · rw [ht];exact h.total_cap
  · intro i;rw [hp,pair_relabel];exact h.main (e i)
  · intro i j;rw [pair_relabel];exact h.maximal (e i) (e j)
  · simp_rw [ht,hp];rw [Equiv.sum_comp e (fun i => lpNorm p (pair X i))];exact h.linear_failure

theorem frame_box_of_base {p k A d ell u v w rho : ℝ}
    (base : ∀ X : Fin 3 → Fin 3 → ℝ, Frame p k A d X →
      (∀ i h, i ≠ h → 0 ≤ pair X i h) →
      (∀ i h, i ≠ h → |pair X i h| ≤ rho*pair X i i) →
      -u ≤ X 0 0 ∧ X 0 0 ≤ -ell ∧ v ≤ X 0 1 ∧ X 0 1 ≤ w)
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p k A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ rho*pair X i i) :
    ∀ j i, if j=i then -u ≤ X j i ∧ X j i ≤ -ell else v ≤ X j i ∧ X j i ≤ w := by
  have permuted (e : Equiv.Perm (Fin 3)) :
      -u ≤ X (e 0) (e 0) ∧ X (e 0) (e 0) ≤ -ell ∧
      v ≤ X (e 0) (e 1) ∧ X (e 0) (e 1) ≤ w := by
    apply base (relabel e X) (frame_relabel hX e)
    · intro i j hij
      rw [pair_relabel]
      exact hsign (e i) (e j) (e.injective.ne hij)
    · intro i j hij
      rw [pair_relabel]
      exact hratio (e i) (e j) (e.injective.ne hij)
  have h0 := permuted (Equiv.refl (Fin 3))
  have h01 := permuted (Equiv.swap (0 : Fin 3) 1)
  have h02 := permuted (Equiv.swap (0 : Fin 3) 2)
  have h12 := permuted (Equiv.swap (1 : Fin 3) 2)
  have h120 := permuted ((Equiv.swap (1 : Fin 3) 2).trans (Equiv.swap 0 1))
  have h201 := permuted ((Equiv.swap (0 : Fin 3) 1).trans (Equiv.swap 1 2))
  norm_num [Equiv.swap_apply_def] at h0 h01 h02 h12 h120 h201
  intro j i
  fin_cases j <;> fin_cases i <;> simp only [ite_true,ite_false]
  · exact ⟨h0.1,h0.2.1⟩
  · exact h0.2.2
  · exact h12.2.2
  · exact h01.2.2
  · exact ⟨h01.1,h01.2.1⟩
  · exact h120.2.2
  · exact h201.2.2
  · exact h02.2.2
  · exact ⟨h02.1,h02.2.1⟩

theorem frame_ratio_of_base {p k A d rho R : ℝ}
    (base : ∀ X : Fin 3 → Fin 3 → ℝ, Frame p k A d X →
      (∀ i h, i ≠ h → 0 ≤ pair X i h) →
      (∀ i h, i ≠ h → |pair X i h| ≤ rho*pair X i i) →
      pair X 0 1 ≤ R*pair X 0 0)
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p k A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ rho*pair X i i) :
    ∀ i h, i ≠ h → |pair X i h| ≤ R*pair X i i := by
  have permuted (e : Equiv.Perm (Fin 3)) :
      pair X (e 0) (e 1) ≤ R*pair X (e 0) (e 0) := by
    have hh := base (relabel e X) (frame_relabel hX e)
      (fun i j hij => by rw [pair_relabel];exact hsign (e i) (e j) (e.injective.ne hij))
      (fun i j hij => by rw [pair_relabel];exact hratio (e i) (e j) (e.injective.ne hij))
    simpa only [pair_relabel,Function.comp_apply] using hh
  have h0 := permuted (Equiv.refl (Fin 3))
  have h01 := permuted (Equiv.swap (0 : Fin 3) 1)
  have h02 := permuted (Equiv.swap (0 : Fin 3) 2)
  have h12 := permuted (Equiv.swap (1 : Fin 3) 2)
  have h120 := permuted ((Equiv.swap (1 : Fin 3) 2).trans (Equiv.swap 0 1))
  have h201 := permuted ((Equiv.swap (0 : Fin 3) 1).trans (Equiv.swap 1 2))
  norm_num [Equiv.swap_apply_def] at h0 h01 h02 h12 h120 h201
  intro i j hij
  rw [abs_of_nonneg (hsign i j hij)]
  fin_cases i <;> fin_cases j <;> try contradiction
  all_goals first | exact h0 | exact h01 | exact h02 | exact h12 | exact h120 | exact h201

end HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction
open scoped BigOperators
namespace HlawkaSchatten.DiagonalCutoff6


theorem pair_eq_of_distinct (X : Fin 3 → Fin 3 → ℝ) (i j l : Fin 3)
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) : pair X i = X j+X l := by
  fin_cases i <;> fin_cases j <;> fin_cases l <;> try contradiction
  all_goals first
    | exact pair0 X
    | exact (pair0 X).trans (add_comm _ _)
    | exact pair1 X
    | exact (pair1 X).trans (add_comm _ _)
    | exact pair2 X
    | exact (pair2 X).trans (add_comm _ _)

theorem frame_linear_data {p k A d : ℝ} (hp : 1 ≤ p) (X : Fin 3 → Fin 3 → ℝ)
    (h : Frame p k A d X) :
    LinearData k A d X (fun j => lpNorm p (X j))
      (fun i => lpNorm p (pair X i)) (lpNorm p (total X)) := by
  have hn (j : Fin 3) := lpNorm_nonneg p (X j)
  have hs : lpNorm p (X 0)+lpNorm p (X 1)+lpNorm p (X 2)=3 := by
    simpa [Fin.sum_univ_three] using h.sum
  constructor
  · exact hs
  · exact hn
  · exact h.row_total
  · exact h.total_one
  · exact h.total_cap
  · intro j i;exact abs_le.mp (norm_apply_le_lpNorm hp (X j) i)
  · intro i;simpa [total_eq] using abs_le.mp (norm_apply_le_lpNorm hp (total X) i)
  · intro i;exact lpNorm_nonneg p (pair X i)
  · intro i;fin_cases i
    · change lpNorm p (pair X 0) ≤ 3-lpNorm p (X 0)
      rw [pair0];linarith only [lpNorm_add hp (X 1) (X 2),hs]
    · change lpNorm p (pair X 1) ≤ 3-lpNorm p (X 1)
      rw [pair1];linarith only [lpNorm_add hp (X 0) (X 2),hs]
    · change lpNorm p (pair X 2) ≤ 3-lpNorm p (X 2)
      rw [pair2];linarith only [lpNorm_add hp (X 0) (X 1),hs]
  · exact h.main
  · exact h.maximal
  · intro i
    have hh := lpNorm_add hp (total X) (-X i)
    simpa [pair,sub_eq_add_neg] using hh
  · intro i
    have hh := lpNorm_add hp (pair X i) (X i)
    simpa [pair] using hh
  · intro i j l hij hil hjl
    rw [pair_eq_of_distinct X i j l hij hil hjl]
    have hh := lpNorm_add hp (X j+X l) (-X l)
    have he : X j+X l+-X l = X j := by abel
    rw [he,lpNorm_neg] at hh
    linarith
  · simpa [Fin.sum_univ_three] using h.linear_failure

theorem linear_data_bounds {k A d T : ℝ} {X : Fin 3 → Fin 3 → ℝ} {N P : Fin 3 → ℝ}
    (h : LinearData k A d X N P T) (hA : A ≤ 3) :
    (∀ j i, -3 ≤ X j i ∧ X j i ≤ 3) ∧
    (∀ j, -3 ≤ N j ∧ N j ≤ 3) ∧ (∀ i, -3 ≤ P i ∧ P i ≤ 3) ∧ (-3 ≤ T ∧ T ≤ 3) := by
  have hN (j : Fin 3) : 0 ≤ N j ∧ N j ≤ 3 := by
    refine ⟨h.Nnonneg j,?_⟩
    exact ((h.Ntotal j).trans h.Tcap).trans hA
  refine ⟨?_,?_,?_,?_⟩
  · intro j i;have hc := h.coord j i;have hn := hN j;constructor <;> linarith
  · intro j;have hn := hN j;constructor <;> linarith
  · intro i;have hn := hN i;have ht := h.Ptriangle i
    have hz := h.Pnonneg i;constructor <;> linarith
  · constructor <;> linarith only [h.Tone,h.Tcap,hA]

theorem positive_pair_majorant {p a rho alpha : ℝ}
    (hp : 1 ≤ p) (ha : 0 < a) (hap : a ≤ p)
    (hrho : 0 < rho) (hrho1 : rho ≤ 1) (halpha : 0 ≤ alpha)
    (hc1 : 1+rho^a ≤ (1+alpha*rho)^a)
    (hc2 : 1+2*rho^a ≤ (1+2*alpha*rho)^a)
    (X : Fin 3 → Fin 3 → ℝ)
    (hm : ∀ i, 0 ≤ pair X i i)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ rho*pair X i i)
    (i j l : Fin 3) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    lpNorm p (pair X i) ≤ pair X i i+alpha*(pair X i j+pair X i l) := by
  rw [HlawkaSchatten.DiagonalRealBundle.lpNorm_eq3 p _ hij hil hjl]
  have hh := signed_majorant hp ha hap hrho hrho1 halpha hc1 hc2 (hm i)
    (hratio i j hij) (hratio i l hil)
  simpa only [abs_of_nonneg (hsign i j hij),abs_of_nonneg (hsign i l hil)] using hh

theorem frame_weaken {p k A d k' A' d' : ℝ} {X : Fin 3 → Fin 3 → ℝ}
    (hp : 1 ≤ p) (h : Frame p k A d X) (hk : k' ≤ k) (hA : A ≤ A') (hd : d' ≤ d) :
    Frame p k' A' d' X := by
  have f := frame_linear_data hp X h
  have hs : (∑ i, lpNorm p (pair X i)) ≤ 6 := by
    rw [Fin.sum_univ_three]
    have hh := f.sum
    linarith only [f.Ptriangle 0,f.Ptriangle 1,f.Ptriangle 2,hh]
  constructor
  · exact h.sum
  · exact h.row_total
  · exact h.total_one
  · exact h.total_cap.trans hA
  · intro i
    exact (mul_le_mul_of_nonneg_right hd (lpNorm_nonneg p (pair X i))).trans (h.main i)
  · exact h.maximal
  · have hh := mul_le_mul_of_nonneg_right hk (sub_nonneg.mpr hs)
    linarith only [hh,h.linear_failure]

end HlawkaSchatten.DiagonalCutoff6
set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
namespace HlawkaSchatten.DiagonalCutoff4
theorem raw_linear_data {p k A : ℝ} (hp : 1 ≤ p) (X : Fin 3 → Fin 3 → ℝ)
    (h : RawFrame p k A X) :
    RawLinearData k A X (fun j => lpNorm p (X j))
      (fun i => lpNorm p (pair X i)) (lpNorm p (total X)) := by
  have hn (j : Fin 3) := lpNorm_nonneg p (X j)
  have hs : lpNorm p (X 0)+lpNorm p (X 1)+lpNorm p (X 2)=3 := by
    simpa [Fin.sum_univ_three] using h.sum
  constructor
  · exact hs
  · exact hn
  · exact h.row_total
  · exact h.total_one
  · exact h.total_cap
  · intro j i;exact abs_le.mp (norm_apply_le_lpNorm hp (X j) i)
  · intro i;simpa [total_eq] using abs_le.mp (norm_apply_le_lpNorm hp (total X) i)
  · intro i;exact lpNorm_nonneg p (pair X i)
  · intro i;fin_cases i
    · change lpNorm p (pair X 0) ≤ 3-lpNorm p (X 0)
      rw [pair0];linarith only [lpNorm_add hp (X 1) (X 2),hs]
    · change lpNorm p (pair X 1) ≤ 3-lpNorm p (X 1)
      rw [pair1];linarith only [lpNorm_add hp (X 0) (X 2),hs]
    · change lpNorm p (pair X 2) ≤ 3-lpNorm p (X 2)
      rw [pair2];linarith only [lpNorm_add hp (X 0) (X 1),hs]
  · intro i
    have hh := lpNorm_add hp (total X) (-X i)
    simpa [pair,sub_eq_add_neg] using hh
  · intro i
    have hh := lpNorm_add hp (pair X i) (X i)
    simpa [pair] using hh
  · intro i j l hij hil hjl
    rw [pair_eq_of_distinct X i j l hij hil hjl]
    have hh := lpNorm_add hp (X j+X l) (-X l)
    have he : X j+X l+-X l = X j := by abel
    rw [he,lpNorm_neg] at hh
    linarith
  · simpa [Fin.sum_univ_three] using h.linear_failure

theorem raw_linear_data_bounds {k A T : ℝ} {X : Fin 3 → Fin 3 → ℝ} {N P : Fin 3 → ℝ}
    (h : RawLinearData k A X N P T) (hA : A ≤ 3) :
    (∀ j i, -3 ≤ X j i ∧ X j i ≤ 3) ∧
    (∀ j, -3 ≤ N j ∧ N j ≤ 3) ∧ (∀ i, -3 ≤ P i ∧ P i ≤ 3) ∧ (-3 ≤ T ∧ T ≤ 3) := by
  have hN (j : Fin 3) : 0 ≤ N j ∧ N j ≤ 3 := by
    refine ⟨h.Nnonneg j,?_⟩
    exact ((h.Ntotal j).trans h.Tcap).trans hA
  refine ⟨?_,?_,?_,?_⟩
  · intro j i;have hc := h.coord j i;have hn := hN j;constructor <;> linarith
  · intro j;have hn := hN j;constructor <;> linarith
  · intro i;have hn := hN i;have ht := h.Ptriangle i
    have hz := h.Pnonneg i;constructor <;> linarith
  · constructor <;> linarith only [h.Tone,h.Tcap,hA]



theorem abs_signValue (b : Bool) : |signValue b|=1 := by
  cases b <;> norm_num [signValue]

theorem abs_signedPair (X : Fin 3 → Fin 3 → ℝ) (signs : Fin 3 → Fin 3 → Bool) (i h : Fin 3) :
    |signedPair X signs i h|=|pair X i h| := by
  simp [signedPair,abs_mul,abs_signValue]

theorem chart_majorant {p k A d a rho alpha beta : ℝ}
    (hp : 1 ≤ p) (ha : 0 < a) (hap : a ≤ p)
    (hrho : 0 < rho) (hrho1 : rho ≤ 1) (halpha : 0 ≤ alpha) (hbeta : 0 ≤ beta)
    (hcorner1 : 1+rho^a ≤ (1+alpha*rho)^a)
    (hcorner2 : 1+2*rho^a ≤ (1+(alpha+beta)*rho)^a)
    (X : Fin 3 → Fin 3 → ℝ) (orders : Fin 3 → Fin 3 → Fin 3)
    (signs : Fin 3 → Fin 3 → Bool) (hX : OrderedChart p k A d X orders signs)
    (i : Fin 3)
    (hratio : signedPair X signs i (orders i 1) ≤ rho*signedPair X signs i (orders i 0)) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0)+
      alpha*signedPair X signs i (orders i 1)+beta*signedPair X signs i (orders i 2) := by
  obtain ⟨h2,h21,h10⟩ := hX.ordered i
  have h1 : 0 ≤ signedPair X signs i (orders i 1) := h2.trans h21
  have h0 : 0 ≤ signedPair X signs i (orders i 0) := h1.trans h10
  have hh := ordered_majorant (M := signedPair X signs i (orders i 0))
    (u := signedPair X signs i (orders i 1)) (v := signedPair X signs i (orders i 2)) hp ha hap hrho hrho1 halpha hbeta hcorner1 hcorner2 h0
    (by simpa only [abs_of_nonneg h1,abs_of_nonneg h2] using h21)
    (by simpa only [abs_of_nonneg h1] using hratio)
  have he := HlawkaSchatten.DiagonalRealBundle.lpNorm_eq3 p (pair X i)
    (i := orders i 0) (j := orders i 1) (k := orders i 2)
    ((hX.permutation i).1.ne (by decide)) ((hX.permutation i).1.ne (by decide))
    ((hX.permutation i).1.ne (by decide))
  rw [he]
  calc
    _ ≤ signedPair X signs i (orders i 0)+alpha*|signedPair X signs i (orders i 1)|+
        beta*|signedPair X signs i (orders i 2)| := by
      simpa only [abs_signedPair] using hh
    _ = _ := by rw [abs_of_nonneg h1,abs_of_nonneg h2]

end HlawkaSchatten.DiagonalCutoff4

set_option autoImplicit false
namespace HlawkaSchatten.DiagonalCutoff4

theorem rational_powers_le (a b c d m n : ℕ) (hb : 0 < b) (hd : 0 < d)
    (h : a^m*d^n ≤ c^n*b^m) :
    ((a : ℝ)/b)^m ≤ ((c : ℝ)/d)^n := by
  rw [div_pow,div_pow]
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  apply (div_le_div_iff₀ (pow_pos hb' m) (pow_pos hd' n)).mpr
  exact_mod_cast h

theorem rectangle_budgets {a lo hi c alpha pl ph : ℝ}
    (hl : lo^a ≤ pl) (hh : hi^a ≤ ph)
    (h00 : 1+2*pl ≤ (c+2*alpha*lo)^a)
    (h10 : 1+ph+pl ≤ (c+alpha*(hi+lo))^a)
    (h11 : 1+2*ph ≤ (c+2*alpha*hi)^a) :
    1+2*lo^a ≤ (c+2*alpha*lo)^a ∧
    1+hi^a+lo^a ≤ (c+alpha*(hi+lo))^a ∧
    1+2*hi^a ≤ (c+2*alpha*hi)^a := by
  constructor
  · linarith only [hl,h00]
  constructor
  · linarith only [hl,hh,h10]
  · linarith only [hh,h11]

theorem sum_two_bounds {x y X Y z : ℝ} (hx : x ≤ X) (hy : y ≤ Y)
    (hz : X+2*Y ≤ z) : x+2*y ≤ z := by
  linarith only [hx,hy,hz]

theorem three_bounds {x X : ℝ} (hx : x ≤ X) (hX : 3*X ≤ 1) : x+x+x ≤ 1 := by
  linarith only [hx,hX]

end HlawkaSchatten.DiagonalCutoff4

open HlawkaSchatten.DiagonalCutoff4
namespace HlawkaSchatten.DiagonalConstruction
variable {ι : Type*} [Fintype ι]
theorem hlawkaDeficit_eq (p K : ℝ) (x y z : ι → ℝ) :
    hlawkaDeficit p K x y z =
      K * pairGapSum (lpNorm p) x y z - tripleGap (lpNorm p) x y z := by
  unfold hlawkaDeficit pairGapSum pairGap tripleGap
  ring
end HlawkaSchatten.DiagonalConstruction
namespace HlawkaSchatten.DiagonalFailureBundle.Failure
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
section Deficit
variable {ι : Type*} [Fintype ι]

theorem hlawkaDeficit_eq (p K : ℝ) (x y z : ι → ℝ) :
    hlawkaDeficit p K x y z =
      K * pairGapSum (lpNorm p) x y z - tripleGap (lpNorm p) x y z := by
  unfold hlawkaDeficit pairGapSum pairGap tripleGap
  ring

theorem hlawkaDeficit_swap_left (p K : ℝ) (x y z : ι → ℝ) :
    hlawkaDeficit p K y x z = hlawkaDeficit p K x y z := by
  simp only [hlawkaDeficit, add_comm, add_left_comm, add_assoc]

theorem hlawkaDeficit_swap_right (p K : ℝ) (x y z : ι → ℝ) :
    hlawkaDeficit p K x z y = hlawkaDeficit p K x y z := by
  simp only [hlawkaDeficit, add_comm, add_left_comm, add_assoc]

theorem hlawkaDeficit_smul {p : ℝ} (hp : 0 < p) (K c : ℝ) (x y z : ι → ℝ) :
    hlawkaDeficit p K (c • x) (c • y) (c • z) = |c| * hlawkaDeficit p K x y z := by
  simp only [hlawkaDeficit, ← smul_add, lpNorm_smul hp]
  ring

theorem scalarEnvelopeRoot_lt_one {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) (hq1 : q < 1) :
    scalarEnvelopeRoot p q < 1 := by
  have hpow : q ^ p < 1 := by
    simpa only [Real.one_rpow] using Real.rpow_lt_rpow hq hq1 hp
  have hbase : 0 ≤ (1 + q ^ p) / 2 := by positivity
  have hroot := Real.rpow_lt_rpow hbase (show (1 + q ^ p) / 2 < 1 by linarith)
    (one_div_pos.mpr hp)
  simpa only [Real.one_rpow, scalarEnvelopeRoot] using hroot

theorem scalarEnvelope_denominator_pos {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) (hq1 : q < 1) :
    0 < 2 * (1 - scalarEnvelopeRoot p q) := by
  have h := scalarEnvelopeRoot_lt_one hp hq hq1
  linarith

theorem failure_ne_zero {p K : ℝ} (hp : 1 ≤ p) (hK : 1 ≤ K)
    (x y z : ι → ℝ) (hf : hlawkaDeficit p K x y z < 0) :
    x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 := by
  have hfirst (u v w : ι → ℝ) (h : hlawkaDeficit p K u v w < 0) : u ≠ 0 := by
    intro hu
    subst u
    simp only [hlawkaDeficit, lpNorm_zero (zero_lt_one.trans_le hp), zero_add] at h
    have ht := lpNorm_add hp v w
    have hm := mul_nonneg (sub_nonneg.mpr hK)
      (show 0 ≤ lpNorm p v + lpNorm p w - lpNorm p (v + w) by linarith)
    nlinarith
  refine ⟨hfirst x y z hf, hfirst y x z ?_, hfirst z x y ?_⟩
  · rwa [hlawkaDeficit_swap_left]
  · rwa [hlawkaDeficit_swap_left, hlawkaDeficit_swap_right]

theorem normalized_failure_total_lt_one {p K : ℝ} (hp : 1 ≤ p) (hK : 0 ≤ K)
    (x y z : ι → ℝ) (hS : lpNorm p x + lpNorm p y + lpNorm p z = 1)
    (hf : hlawkaDeficit p K x y z < 0) : lpNorm p (x + y + z) < 1 := by
  rw [hlawkaDeficit_eq, tripleGap, hS] at hf
  have hprod := mul_nonneg hK (pairGapSum_nonneg hp x y z)
  linarith

theorem normalized_failure_ratio_lt_envelope {p K : ℝ} (hp : 1 < p) (hK : 1 ≤ K)
    (x y z : ι → ℝ) (hS : lpNorm p x + lpNorm p y + lpNorm p z = 1)
    (hf : hlawkaDeficit p K x y z < 0) :
    K < scalarEnvelope p (lpNorm p (x + y + z)) := by
  have hp0 := zero_lt_one.trans hp
  have hn := failure_ne_zero hp.le hK x y z hf
  have hq0 := lpNorm_nonneg p (x + y + z)
  have hq1 := normalized_failure_total_lt_one hp.le (by linarith) x y z hS hf
  have hP := normalized_pair_sum_le hp x y z hn.1 hn.2.1 hn.2.2 hS
  have hden := scalarEnvelope_denominator_pos hp0 hq0 hq1
  have hgap : 2 * (1 - scalarEnvelopeRoot p (lpNorm p (x + y + z))) ≤
      pairGapSum (lpNorm p) x y z := by
    dsimp only [pairGapSum, pairGap]
    linarith
  have hgap0 : 0 < pairGapSum (lpNorm p) x y z := hden.trans_le hgap
  have hR : K < (1 - lpNorm p (x + y + z)) / pairGapSum (lpNorm p) x y z := by
    rw [lt_div_iff₀ hgap0]
    rw [hlawkaDeficit_eq, tripleGap, hS] at hf
    linarith
  exact hR.trans_le (div_le_div_of_nonneg_left (by linarith) hden hgap)

/-- The envelope hypothesis at `q` confines the normalized total below `q`. -/
theorem normalized_failure_total_lt_q {p K q : ℝ} (hp : 1 < p) (hK : 1 ≤ K)
    (hq0 : 0 < q) (hq1 : q < 1) (henvelope : scalarEnvelope p q < K)
    (x y z : ι → ℝ) (hS : lpNorm p x + lpNorm p y + lpNorm p z = 1)
    (hf : hlawkaDeficit p K x y z < 0) :
    lpNorm p (x + y + z) < q := by
  have hT1 := normalized_failure_total_lt_one hp.le (by linarith) x y z hS hf
  have henv := normalized_failure_ratio_lt_envelope hp hK x y z hS hf
  by_contra hn
  have hle : q ≤ lpNorm p (x + y + z) := le_of_not_gt hn
  have hm := antitoneOn_scalarEnvelope hp.le
    (show q ∈ Set.Ico 0 1 from ⟨hq0.le, hq1⟩)
    (show lpNorm p (x + y + z) ∈ Set.Ico 0 1 from ⟨lpNorm_nonneg p _, hT1⟩) hle
  linarith

end Deficit

/-- Scaled normalization: singleton norms sum to 3, each at most the total,
and the total is below `3q`. -/
theorem scaled_failure {p K q : ℝ} (hp : 1 < p) (hK : 1 ≤ K)
    (hq0 : 0 < q) (hq1 : q < 1) (henvelope : scalarEnvelope p q < K)
    (x y z : Fin 3 → ℝ) (hf : hlawkaDeficit p K x y z < 0) :
    ∃ x y z : Fin 3 → ℝ, hlawkaDeficit p K x y z < 0 ∧
      lpNorm p x + lpNorm p y + lpNorm p z = 3 ∧
      lpNorm p x ≤ lpNorm p (x + y + z) ∧
      lpNorm p y ≤ lpNorm p (x + y + z) ∧
      lpNorm p z ≤ lpNorm p (x + y + z) ∧
      lpNorm p (x + y + z) < 3 * q := by
  have hp0 : 0 < p := by linarith
  obtain ⟨x, y, z, hf, hS, hxT, hyT, hzT⟩ := exists_normalized_failure hp0 hK x y z hf
  have hT := normalized_failure_total_lt_q hp hK hq0 hq1 henvelope x y z hS hf
  have h3 : |(3 : ℝ)| = 3 := abs_of_pos (by norm_num)
  have hsum : (3 : ℝ) • x + (3 : ℝ) • y + (3 : ℝ) • z = (3 : ℝ) • (x + y + z) := by
    rw [smul_add, smul_add]
  refine ⟨(3 : ℝ) • x, (3 : ℝ) • y, (3 : ℝ) • z, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hlawkaDeficit_smul hp0, h3]
    linarith
  · rw [lpNorm_smul hp0, lpNorm_smul hp0, lpNorm_smul hp0, h3]
    linarith
  · rw [hsum, lpNorm_smul hp0, lpNorm_smul hp0, h3]
    linarith
  · rw [hsum, lpNorm_smul hp0, lpNorm_smul hp0, h3]
    linarith
  · rw [hsum, lpNorm_smul hp0, lpNorm_smul hp0, h3]
    linarith
  · rw [hsum, lpNorm_smul hp0, h3]
    linarith


end HlawkaSchatten.DiagonalFailureBundle.Failure
namespace HlawkaSchatten.DiagonalFailureBundle
theorem orient_add (e : Equiv.Perm (Fin 3)) (s x y : Fin 3 → ℝ) :
    orient e s (x + y) = orient e s x + orient e s y := by
  ext i
  exact mul_add _ _ _
theorem lpNorm_orient (p : ℝ) (e : Equiv.Perm (Fin 3)) (s x : Fin 3 → ℝ)
    (hs : ∀ i, |s i| = 1) : lpNorm p (orient e s x) = lpNorm p x := by
  calc
    _ = lpNorm p (x ∘ e) := by simp [lpNorm, orient, hs, Real.norm_eq_abs]
    _ = _ := lpNorm_comp_equiv p x e
theorem hlawkaDeficit_orient (p K : ℝ) (e : Equiv.Perm (Fin 3)) (s x y z : Fin 3 → ℝ)
    (hs : ∀ i, |s i| = 1) :
    hlawkaDeficit p K (orient e s x) (orient e s y) (orient e s z) =
      hlawkaDeficit p K x y z := by
  simp only [hlawkaDeficit, ← orient_add, lpNorm_orient p e s _ hs]
end HlawkaSchatten.DiagonalFailureBundle
namespace HlawkaSchatten.DiagonalCutoff8
theorem norm_le_three_root_max {p : ℝ} (hp : 0 < p) (x : Fin 3 → ℝ)
    (i : Fin 3) (hi : ∀ j, |x j| ≤ |x i|) :
    lpNorm p x ≤ (3 : ℝ) ^ (1 / p) * |x i| := by
  have hsum : (∑ j, |x j| ^ p) ≤ 3 * |x i| ^ p := by
    calc
      _ ≤ ∑ _ : Fin 3, |x i| ^ p :=
        Finset.sum_le_sum fun j _ ↦ Real.rpow_le_rpow (abs_nonneg _) (hi j) hp.le
      _ = _ := by simp
  have h := Real.rpow_le_rpow
    (Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (abs_nonneg (x j)) p)
    hsum (one_div_nonneg.mpr hp.le)
  rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg (abs_nonneg _) _),
    ← Real.rpow_mul (abs_nonneg (x i)), mul_one_div_cancel hp.ne', Real.rpow_one] at h
  simpa only [lpNorm, Real.norm_eq_abs] using h
end HlawkaSchatten.DiagonalCutoff8
namespace HlawkaSchatten.DiagonalRealBundle
theorem exists_ordered_indices (a : Fin 3 → ℝ) :
    ∃ j k l : Fin 3, j ≠ k ∧ j ≠ l ∧ k ≠ l ∧ a k ≤ a l ∧ a l ≤ a j := by
  by_cases h01 : a 0 ≤ a 1
  · by_cases h12 : a 1 ≤ a 2
    · exact ⟨2, 0, 1, by decide, by decide, by decide, h01, h12⟩
    · by_cases h02 : a 0 ≤ a 2
      · exact ⟨1, 0, 2, by decide, by decide, by decide, h02, le_of_not_ge h12⟩
      · exact ⟨1, 2, 0, by decide, by decide, by decide, le_of_not_ge h02, h01⟩
  · by_cases h02 : a 0 ≤ a 2
    · exact ⟨2, 1, 0, by decide, by decide, by decide, le_of_not_ge h01, h02⟩
    · by_cases h12 : a 1 ≤ a 2
      · exact ⟨0, 1, 2, by decide, by decide, by decide, h12, le_of_not_ge h02⟩
      · exact ⟨0, 2, 1, by decide, by decide, by decide, le_of_not_ge h12, le_of_not_ge h01⟩
end HlawkaSchatten.DiagonalRealBundle

set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalRealBundle
open HlawkaSchatten.DiagonalFailureBundle
namespace HlawkaSchatten.DiagonalCutoff4

theorem exists_raw_failure {p q k : ℝ} (hp : 1 < p)
    (hq0 : 0 < q) (hq1 : q < 1) (hk : 1 ≤ k)
    (hlinear : k < cyclicConstant p) (henvelope : scalarEnvelope p q < cyclicConstant p)
    (x y z : Fin 3 → ℝ) (hf : hlawkaDeficit p (cyclicConstant p) x y z < 0) :
    ∃ X : Fin 3 → Fin 3 → ℝ, RawFrame p k (3*q) X ∧
      tripleDeficit p (cyclicConstant p) X < 0 := by
  obtain ⟨x,y,z,hf,hS,hxT,hyT,hzT,hTq⟩ :=
    Failure.scaled_failure hp (by linarith) hq0 (by linarith) henvelope x y z hf
  have hG0 := pairGapSum_nonneg hp.le x y z
  have hG : k*pairGapSum (lpNorm p) x y z+lpNorm p (x+y+z) < 3 := by
    have h := hf
    rw [hlawkaDeficit_eq,tripleGap,hS] at h
    have hmul := mul_le_mul_of_nonneg_right hlinear.le hG0
    linarith
  have hfail : lpNorm p (x+y+z)-k*(lpNorm p (y+z)+lpNorm p (x+z)+lpNorm p (x+y)) ≤ 3-6*k := by
    dsimp only [pairGapSum,pairGap] at hG
    nlinarith only [hG,congrArg (fun s : ℝ => k*s) hS]
  refine ⟨![x,y,z],?_,?_⟩
  · constructor
    · simpa [Fin.sum_univ_three] using hS
    · intro i
      fin_cases i
      · simpa [total_eq] using hxT
      · simpa [total_eq] using hyT
      · simpa [total_eq] using hzT
    · simp [total_eq]
      linarith only [hxT,hyT,hzT,hS]
    · simpa [total_eq] using hTq.le
    · simpa [total_eq,pair0,pair1,pair2,Fin.sum_univ_three] using hfail
  · exact hf

theorem signedPair_choose (X : Fin 3 → Fin 3 → ℝ) (i h : Fin 3) :
    signedPair X (fun i h => decide (0 ≤ pair X i h)) i h = |pair X i h| := by
  by_cases hh : 0 ≤ pair X i h
  · simp [signedPair,signValue,hh,abs_of_nonneg hh]
  · simp [signedPair,signValue,hh,abs_of_neg (lt_of_not_ge hh)]

theorem exists_ordered_chart {p k A d : ℝ} (hp : 0 < p) (hd : 0 ≤ d)
    (hdroot : d*(3 : ℝ)^(1/p) ≤ 1)
    (X : Fin 3 → Fin 3 → ℝ) (hX : RawFrame p k A X) :
    ∃ orders signs, OrderedChart p k A d X orders signs := by
  classical
  have hsort (i : Fin 3) : ∃ o : Fin 3 → Fin 3, Function.Bijective o ∧
      |pair X i (o 2)| ≤ |pair X i (o 1)| ∧ |pair X i (o 1)| ≤ |pair X i (o 0)| := by
    obtain ⟨j,k,l,hjk,hjl,hkl,hlo,hhi⟩ := exists_ordered_indices (fun h => |pair X i h|)
    let o : Fin 3 → Fin 3 := ![j,l,k]
    have hinj : Function.Injective o := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all [o,Ne.symm hjk,Ne.symm hjl,Ne.symm hkl]
    exact ⟨o,hinj.bijective_of_finite,hlo,hhi⟩
  choose orders hperm hsmall hbig using hsort
  let signs : Fin 3 → Fin 3 → Bool := fun i h => decide (0 ≤ pair X i h)
  refine ⟨orders,signs,hX,hperm,?_,?_⟩
  · intro i
    have hmax (h : Fin 3) : |pair X i h| ≤ |pair X i (orders i 0)| := by
      obtain ⟨j,rfl⟩ := (hperm i).2 h
      fin_cases j
      · exact le_rfl
      · exact hbig i
      · exact (hsmall i).trans (hbig i)
    have hn := HlawkaSchatten.DiagonalCutoff8.norm_le_three_root_max hp (pair X i) (orders i 0) hmax
    have h1 := mul_le_mul_of_nonneg_left hn hd
    have h2 := mul_le_mul_of_nonneg_right hdroot (abs_nonneg (pair X i (orders i 0)))
    change d*lpNorm p (pair X i) ≤ signedPair X (fun i h => decide (0 ≤ pair X i h)) i (orders i 0)
    rw [signedPair_choose]
    nlinarith only [h1,h2]
  · intro i
    simp only [signs,signedPair_choose]
    exact ⟨abs_nonneg _,hsmall i,hbig i⟩

def transform (r c : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool)
    (X : Fin 3 → Fin 3 → ℝ) : Fin 3 → Fin 3 → ℝ :=
  fun j h => signValue (s h)*X (r j) (c h)

theorem total_transform (r c : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool)
    (X : Fin 3 → Fin 3 → ℝ) :
    total (transform r c s X) = fun h => signValue (s h)*total X (c h) := by
  ext h
  simp only [total,Finset.sum_apply,transform,← Finset.mul_sum]
  rw [Equiv.sum_comp r (fun j => X j (c h))]

theorem pair_transform (r c : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool)
    (X : Fin 3 → Fin 3 → ℝ) (i : Fin 3) :
    pair (transform r c s X) i = fun h => signValue (s h)*pair X (r i) (c h) := by
  ext h
  simp only [pair,Pi.sub_apply,total_transform,transform]
  ring

theorem norm_transform (p : ℝ) (c : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool)
    (x : Fin 3 → ℝ) :
    lpNorm p (fun h => signValue (s h)*x (c h)) = lpNorm p x := by
  calc
    _ = lpNorm p (x ∘ c) := by simp [lpNorm, Real.norm_eq_abs, abs_mul, abs_signValue]
    _ = _ := lpNorm_comp_equiv p x c

theorem rawFrame_transform {p k A : ℝ} {X : Fin 3 → Fin 3 → ℝ}
    (hX : RawFrame p k A X) (r c : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) :
    RawFrame p k A (transform r c s X) := by
  have hr (j : Fin 3) : lpNorm p (transform r c s X j)=lpNorm p (X (r j)) := norm_transform p c s _
  have ht : lpNorm p (total (transform r c s X))=lpNorm p (total X) := by
    rw [total_transform,norm_transform]
  have hp (i : Fin 3) : lpNorm p (pair (transform r c s X) i)=lpNorm p (pair X (r i)) := by
    rw [pair_transform,norm_transform]
  constructor
  · simp_rw [hr]
    rw [Equiv.sum_comp r (fun j => lpNorm p (X j))]
    exact hX.sum
  · intro j; rw [hr,ht]; exact hX.row_total (r j)
  · rw [ht]; exact hX.total_one
  · rw [ht]; exact hX.total_cap
  · simp_rw [ht,hp]
    rw [Equiv.sum_comp r (fun j => lpNorm p (pair X j))]
    exact hX.linear_failure

theorem signValue_beq_mul (a b : Bool) : signValue (a==b)*signValue b=signValue a := by
  cases a <;> cases b <;> norm_num [signValue]

theorem signedPair_transform (r c : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool)
    (X : Fin 3 → Fin 3 → ℝ) (signs : Fin 3 → Fin 3 → Bool) (i h : Fin 3) :
    signedPair (transform r c s X) (fun i h => signs (r i) (c h)==s h) i h =
      signedPair X signs (r i) (c h) := by
  simp only [signedPair,pair_transform]
  rw [← mul_assoc,signValue_beq_mul]

theorem orderedChart_transform {p k A d : ℝ} {X : Fin 3 → Fin 3 → ℝ}
    {orders : Fin 3 → Fin 3 → Fin 3} {signs : Fin 3 → Fin 3 → Bool}
    (hX : OrderedChart p k A d X orders signs)
    (r c : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) :
    OrderedChart p k A d (transform r c s X)
      (fun i h => c.symm (orders (r i) h)) (fun i h => signs (r i) (c h)==s h) := by
  constructor
  · exact rawFrame_transform hX.raw r c s
  · intro i; exact c.symm.bijective.comp (hX.permutation (r i))
  · intro i
    rw [signedPair_transform,c.apply_symm_apply,pair_transform,norm_transform]
    exact hX.main (r i)
  · intro i
    simp only [signedPair_transform,c.apply_symm_apply]
    exact hX.ordered (r i)


def permutation3 : Fin 6 → Equiv.Perm (Fin 3) := ![
  Equiv.refl _, Equiv.swap 1 2, Equiv.swap 0 1,
  (Equiv.swap 1 2).trans (Equiv.swap 0 1),
  (Equiv.swap 0 1).trans (Equiv.swap 1 2), Equiv.swap 0 2]

theorem permutation_main_0 (o : Fin 3 → Fin 3) (ho : Function.Bijective o)
    (h0 : o 0=0) : o=![0,1,2] ∨ o=![0,2,1] := by
  revert o
  decide

theorem permutation_main_1 (o : Fin 3 → Fin 3) (ho : Function.Bijective o)
    (h0 : o 0=1) : o=![1,0,2] ∨ o=![1,2,0] := by
  revert o
  decide

theorem permutation_main_2 (o : Fin 3 → Fin 3) (ho : Function.Bijective o)
    (h0 : o 0=2) : o=![2,0,1] ∨ o=![2,1,0] := by
  revert o
  decide

theorem normalize_repeated_main (d : Fin 3 → Fin 3) (hd : ¬ Function.Injective d) :
    ∃ ri ci : Fin 6,
      (permutation3 ci).symm (d (permutation3 ri 0)) = 0 ∧
      (permutation3 ci).symm (d (permutation3 ri 1)) = 0 ∧
      ((permutation3 ci).symm (d (permutation3 ri 2)) = 0 ∨
        (permutation3 ci).symm (d (permutation3 ri 2)) = 1) := by
  revert d
  decide


end HlawkaSchatten.DiagonalCutoff4
namespace HlawkaSchatten.DiagonalCutoff4
theorem chart_maximal {p k A d : ℝ} {X : Fin 3 → Fin 3 → ℝ}
    {orders : Fin 3 → Fin 3 → Fin 3} {signs : Fin 3 → Fin 3 → Bool}
    (hX : OrderedChart p k A d X orders signs) (i h : Fin 3) :
    |pair X i h| ≤ signedPair X signs i (orders i 0) := by
  obtain ⟨j,rfl⟩ := (hX.permutation i).2 h
  obtain ⟨h0,h1,h2⟩ := hX.ordered i
  rw [← abs_signedPair X signs i (orders i j)]
  fin_cases j
  · change |signedPair X signs i (orders i 0)| ≤ signedPair X signs i (orders i 0)
    rw [abs_of_nonneg ((h0.trans h1).trans h2)]
  · change |signedPair X signs i (orders i 1)| ≤ signedPair X signs i (orders i 0)
    rw [abs_of_nonneg (h0.trans h1)]
    exact h2
  · change |signedPair X signs i (orders i 2)| ≤ signedPair X signs i (orders i 0)
    rw [abs_of_nonneg h0]
    exact h1.trans h2
end HlawkaSchatten.DiagonalCutoff4

set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
namespace HlawkaSchatten.DiagonalCutoff4

theorem positive_chart_nonnegative {p k A d : ℝ} {X : Fin 3 → Fin 3 → ℝ}
    {orders : Fin 3 → Fin 3 → Fin 3}
    (hX : OrderedChart p k A d X orders (fun _ _ => true)) :
    ∀ i h, 0 ≤ pair X i h := by
  intro i h
  obtain ⟨j,rfl⟩ := (hX.permutation i).2 h
  have hh := hX.ordered i
  simp only [signedPair,signValue,Bool.true_eq,if_true,one_mul] at hh
  fin_cases j
  · exact (hh.1.trans hh.2.1).trans hh.2.2
  · exact hh.1.trans hh.2.1
  · exact hh.1

theorem positive_chart_tailratio {p k A d rho : ℝ} {X : Fin 3 → Fin 3 → ℝ}
    {orders : Fin 3 → Fin 3 → Fin 3}
    (hX : OrderedChart p k A d X orders (fun _ _ => true))
    (hm : ∀ i, orders i 0=i)
    (hbig : ∀ i, pair X i (orders i 1) ≤ rho*pair X i i) :
    ∀ i h, i ≠ h → |pair X i h| ≤ rho*pair X i i := by
  intro i h hih
  rw [abs_of_nonneg (positive_chart_nonnegative hX i h)]
  obtain ⟨j,rfl⟩ := (hX.permutation i).2 h
  have hh := hX.ordered i
  simp only [signedPair,signValue,Bool.true_eq,if_true,one_mul] at hh
  fin_cases j
  · exact (hih (hm i).symm).elim
  · exact hbig i
  · exact hh.2.1.trans (hbig i)

theorem positive_chart_frame {p k k' A d : ℝ} {X : Fin 3 → Fin 3 → ℝ}
    {orders : Fin 3 → Fin 3 → Fin 3}
    (hX : OrderedChart p k A d X orders (fun _ _ => true))
    (hfine : RawFrame p k' A X) (hm : ∀ i, orders i 0=i) :
    Frame p k' A d X := by
  refine ⟨hfine.sum,hfine.row_total,hfine.total_one,hfine.total_cap,?_,?_,hfine.linear_failure⟩
  · intro i
    simpa only [signedPair,signValue,Bool.true_eq,if_true,one_mul,hm] using hX.main i
  · intro i h
    simpa only [signedPair,signValue,Bool.true_eq,if_true,one_mul,hm] using chart_maximal hX i h

theorem positive_tailratio_transform_back {rho : ℝ} (r : Equiv.Perm (Fin 3))
    (X : Fin 3 → Fin 3 → ℝ)
    (hh : ∀ i h, i ≠ h → |pair (transform r r (fun _ => true) X) i h| ≤
      rho*pair (transform r r (fun _ => true) X) i i) :
    ∀ i h, i ≠ h → |pair X i h| ≤ rho*pair X i i := by
  intro i h hih
  have hne : r.symm i ≠ r.symm h := fun he => hih (r.symm.injective he)
  have hh := hh (r.symm i) (r.symm h) hne
  simpa only [pair_transform,signValue,Bool.true_eq,if_true,one_mul,r.apply_symm_apply] using hh

theorem rawFrame_weaken_k {p k k' A : ℝ} {X : Fin 3 → Fin 3 → ℝ}
    (hp : 1 ≤ p) (hX : RawFrame p k A X) (hk : k' ≤ k) : RawFrame p k' A X := by
  have f := raw_linear_data hp X hX
  have hs : (∑ i, lpNorm p (pair X i)) ≤ 6 := by
    rw [Fin.sum_univ_three]
    have hh := f.sum
    linarith only [f.Ptriangle 0,f.Ptriangle 1,f.Ptriangle 2,hh]
  refine ⟨hX.sum,hX.row_total,hX.total_one,hX.total_cap,?_⟩
  have hh := mul_le_mul_of_nonneg_right hk (sub_nonneg.mpr hs)
  linarith only [hh,hX.linear_failure]

end HlawkaSchatten.DiagonalCutoff4

set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
open HlawkaSchatten.DiagonalFailureBundle HlawkaSchatten.DiagonalRealBundle
namespace HlawkaSchatten.DiagonalCutoff4

theorem first_main_root {p : ℝ} (hp : 4 ≤ p) :
    (37991/50000:ℝ)*(3:ℝ)^(1/p) ≤ 1 := by
  have hcap : (3:ℝ)^(1/4:ℝ) ≤ (50000/37991:ℝ) := by
    have h := rpow_le_of_pow_le (x := (3:ℝ)) (X := (50000/37991:ℝ))
      (by norm_num) (by norm_num) 1 4 (by norm_num) (by norm_num)
    simpa using h
  have hmono := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3)
    (one_div_le_one_div_of_le (by norm_num : (0:ℝ)<4) hp)
  nlinarith only [hcap,hmono]

end HlawkaSchatten.DiagonalCutoff4


namespace HlawkaSchatten.DiagonalCutoff12
theorem norm_cap_of_power_budget {p a U : ℝ} (hp : 0 < p) (ha : 0 ≤ a)
    (hap : a ≤ p) (hU : 0 ≤ U) (b x : Fin 3 → ℝ)
    (hb0 : ∀ i, 0 ≤ b i) (hb1 : ∀ i, b i ≤ 1)
    (hx : ∀ i, |x i| ≤ U*b i) (hbudget : (∑ i, (b i)^a) ≤ 1) :
    lpNorm p x ≤ U := by
  have hs : (∑ i, (b i)^p) ≤ 1 :=
    (Finset.sum_le_sum fun i _ => Real.rpow_le_rpow_of_exponent_ge'
      (hb0 i) (hb1 i) ha hap).trans hbudget
  have hsum : (∑ i, ‖x i‖^p) ≤ U^p := by
    calc
      _ ≤ ∑ i, U^p*(b i)^p := by
        apply Finset.sum_le_sum
        intro i _
        rw [Real.norm_eq_abs, ← Real.mul_rpow hU (hb0 i)]
        exact Real.rpow_le_rpow (abs_nonneg _) (hx i) hp.le
      _ = U^p*(∑ i, (b i)^p) := by rw [Finset.mul_sum]
      _ ≤ U^p*1 := mul_le_mul_of_nonneg_left hs (Real.rpow_nonneg hU p)
      _ = U^p := mul_one _
  have h := Real.rpow_le_rpow
    (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (norm_nonneg (x i)) p)
    hsum (one_div_nonneg.mpr hp.le)
  rw [one_div, Real.rpow_rpow_inv hU hp.ne'] at h
  simpa only [lpNorm, one_div] using h
end HlawkaSchatten.DiagonalCutoff12
namespace HlawkaSchatten.DiagonalCutoff6
theorem norm_cap_power_sum {p a C : ℝ} (hp : 0 < p) (ha : 0 ≤ a)
    (hap : a ≤ p) (hC : 0 < C) (x : Fin 3 → ℝ)
    (hx : ∀ i, |x i| ≤ C) (hbudget : (∑ i, |x i|^a) ≤ C^a) :
    lpNorm p x ≤ C := by
  apply HlawkaSchatten.DiagonalCutoff12.norm_cap_of_power_budget hp ha hap hC.le
    (fun i => |x i|/C) x
  · intro i; positivity
  · intro i; exact (div_le_one hC).mpr (hx i)
  · intro i; rw [mul_div_cancel₀ _ hC.ne']
  · simp_rw [Real.div_rpow (abs_nonneg _) hC.le]
    rw [← Finset.sum_div]
    exact (div_le_one (Real.rpow_pos_of_pos hC a)).mpr hbudget
end HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.DiagonalConstruction
theorem cyclicA_pos {p t : ℝ} (ht : 0 ≤ t) : 0 < cyclicA p t := by
  unfold cyclicA
  exact Real.rpow_pos_of_pos (by positivity) _

/-- The cyclic pair-sum norm is nonneg. -/
theorem cyclicB_nonneg (p t : ℝ) : 0 ≤ cyclicB p t := by
  unfold cyclicB
  positivity

/-- Raising `cyclicA` to the `p`-th power recovers `t^p + 2`. -/
theorem cyclicA_rpow {p t : ℝ} (hp : 0 < p) (ht : 0 ≤ t) :
    cyclicA p t ^ p = t ^ p + 2 := by
  rw [cyclicA, ← Real.rpow_mul (by positivity : 0 ≤ t ^ p + 2),
    one_div_mul_cancel hp.ne', Real.rpow_one]

/-- Raising `cyclicB` to the `p`-th power recovers `2|1-t|^p + 2^p`. -/
theorem cyclicB_rpow {p : ℝ} (hp : 0 < p) (t : ℝ) :
    cyclicB p t ^ p = 2 * |1 - t| ^ p + (2 : ℝ) ^ p := by
  rw [cyclicB, ← Real.rpow_mul (by positivity :
    0 ≤ 2 * |1 - t| ^ p + (2 : ℝ) ^ p), one_div_mul_cancel hp.ne', Real.rpow_one]

/-- The denominator of the cyclic ratio is strictly positive for `p > 1`. -/
theorem cyclic_denominator_pos {p t : ℝ} (hp : 1 < p) (ht : 0 ≤ t) :
    0 < 6 * cyclicA p t - 3 * cyclicB p t := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have habs : |1 - t| ^ p ≤ 1 + t ^ p := by
    rcases le_total t 1 with h | h
    · have hpow := Real.rpow_le_rpow (abs_nonneg (1 - t))
        (show |1 - t| ≤ 1 by rw [abs_of_nonneg (sub_nonneg.mpr h)]; linarith) hp0.le
      rw [Real.one_rpow] at hpow
      linarith [Real.rpow_nonneg ht p]
    · have hpow := Real.rpow_le_rpow (abs_nonneg (1 - t))
        (show |1 - t| ≤ t by rw [abs_of_nonpos (sub_nonpos.mpr h)]; linarith) hp0.le
      linarith
  have htwo : (2 : ℝ) < (2 : ℝ) ^ p := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hp
  have hlt : cyclicB p t ^ p < (2 * cyclicA p t) ^ p := by
    rw [cyclicB_rpow hp0, Real.mul_rpow (by norm_num) (cyclicA_pos ht).le,
      cyclicA_rpow hp0 ht]
    nlinarith [Real.rpow_nonneg ht p]
  have h := (Real.rpow_lt_rpow_iff (cyclicB_nonneg p t)
    (mul_nonneg (by norm_num) (cyclicA_pos ht).le) hp0).mp hlt
  linarith

/-- `cyclicA p` is continuous in `t`. -/
theorem continuous_cyclicA {p : ℝ} (hp : 0 < p) : Continuous (cyclicA p) := by
  exact ((Real.continuous_rpow_const hp.le).add continuous_const).rpow_const
    (fun _ ↦ Or.inr (one_div_nonneg.mpr hp.le))

/-- `cyclicB p` is continuous in `t`. -/
theorem continuous_cyclicB {p : ℝ} (hp : 0 < p) : Continuous (cyclicB p) := by
  apply Continuous.rpow_const _ (fun _ ↦ Or.inr (one_div_nonneg.mpr hp.le))
  exact (continuous_const.mul
    ((continuous_const.sub continuous_id).abs.rpow_const
      (fun _ ↦ Or.inr hp.le))).add continuous_const

/-- `cyclicRatio p` is continuous on `[0, ∞)`. -/
theorem continuousOn_cyclicRatio {p : ℝ} (hp : 1 < p) :
    ContinuousOn (cyclicRatio p) (Set.Ici 0) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  apply ContinuousOn.div
  · exact ((continuous_const.mul (continuous_cyclicA hp0)).sub
      (continuous_const.mul (continuous_const.sub continuous_id).abs)).continuousOn
  · exact ((continuous_const.mul (continuous_cyclicA hp0)).sub
      (continuous_const.mul (continuous_cyclicB hp0))).continuousOn
  · intro t ht
    exact (cyclic_denominator_pos hp ht).ne'

/-- The cyclic constant is attained at some `t ∈ [1/2, 2]`. -/
theorem cyclic_maximum_attained {p : ℝ} (hp : 1 < p) :
    ∃ t ∈ Set.Icc (1 / 2 : ℝ) 2, cyclicRatio p t = cyclicConstant p := by
  have hc := (continuousOn_cyclicRatio hp).mono
    (show Set.Icc (1 / 2 : ℝ) 2 ⊆ Set.Ici 0 from fun t ht ↦ by
      simp only [Set.mem_Ici]; linarith [ht.1])
  obtain ⟨t, ht, heq⟩ := isCompact_Icc.exists_sSup_image_eq
    (Set.nonempty_Icc.mpr (by norm_num : (1 / 2 : ℝ) ≤ 2)) hc
  exact ⟨t, ht, heq.symm⟩

/-- Every cyclic ratio on `[1/2, 2]` is at most `cyclicConstant p`. -/
theorem cyclicRatio_le_constant {p t : ℝ} (hp : 1 < p)
    (ht : t ∈ Set.Icc (1 / 2 : ℝ) 2) : cyclicRatio p t ≤ cyclicConstant p := by
  have hc := (continuousOn_cyclicRatio hp).mono
    (show Set.Icc (1 / 2 : ℝ) 2 ⊆ Set.Ici 0 from fun s hs ↦ by
      simp only [Set.mem_Ici]; linarith [hs.1])
  exact le_csSup (isCompact_Icc.image_of_continuousOn hc).bddAbove
    (Set.mem_image_of_mem (cyclicRatio p) ht)

/-- At `t = 2`, the cyclic ratio equals 1. -/
theorem cyclicRatio_two (p : ℝ) : cyclicRatio p 2 = 1 := by
  have hA : 0 < cyclicA p 2 := cyclicA_pos (by norm_num)
  have hB : cyclicB p 2 = cyclicA p 2 := by
    norm_num [cyclicA, cyclicB, add_comm]
  rw [cyclicRatio, hB]
  norm_num only [sub_self, abs_zero, mul_zero, sub_zero]
  have hden : 6 * cyclicA p 2 - 3 * cyclicA p 2 = 3 * cyclicA p 2 := by ring
  rw [hden, div_self (by positivity)]

/-- The cyclic constant is at least 1. -/
theorem one_le_cyclicConstant {p : ℝ} (hp : 1 < p) : 1 ≤ cyclicConstant p := by
  rw [← cyclicRatio_two p]
  exact cyclicRatio_le_constant hp (by norm_num)


end HlawkaSchatten.DiagonalConstruction

set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.DiagonalCutoff4

theorem cyclicA_eq_norm {p t : ℝ} (ht : 0 ≤ t) :
    cyclicA p t = lpNorm p ![t,1,1] := by
  simp only [cyclicA,lpNorm,Fin.sum_univ_three]
  congr 1
  change t^p+2=‖t‖^p+‖(1:ℝ)‖^p+‖(1:ℝ)‖^p
  simp [Real.norm_eq_abs,abs_of_nonneg ht]
  ring

theorem cyclicB_eq_norm (p t : ℝ) :
    cyclicB p t = lpNorm p ![2,1-t,1-t] := by
  simp only [cyclicB,lpNorm,Fin.sum_univ_three]
  congr 1
  change 2*|1-t|^p+2^p=‖(2:ℝ)‖^p+‖1-t‖^p+‖1-t‖^p
  norm_num only [Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2)]
  ring

/-- A witness bound retaining the small positive tails in the pair norm. -/
theorem cyclicConstant_lower_from_bounds {p k t AU CU BL : ℝ}
    (hp : 1 < p) (ht : t ∈ Set.Icc (1/2 : ℝ) 2) (hk : 1/2 ≤ k)
    (hA : cyclicA p t ≤ AU) (hC : (3 : ℝ)^(1/p) ≤ CU) (hB : BL ≤ cyclicB p t)
    (hmargin : (6*k-3)*AU+CU*(2-t) < 3*k*BL) :
    k < cyclicConstant p := by
  have hden := cyclic_denominator_pos hp (show 0 ≤ t by linarith [ht.1])
  have h1 := mul_le_mul_of_nonneg_left hA (show 0 ≤ 6*k-3 by linarith)
  have h2 := mul_le_mul_of_nonneg_right hC (show 0 ≤ 2-t by linarith [ht.2])
  have h3 := mul_le_mul_of_nonneg_left hB (show 0 ≤ 3*k by linarith)
  have hratio : k < cyclicRatio p t := by
    rw [cyclicRatio,abs_of_nonneg (show 0 ≤ 2-t by linarith [ht.2]),lt_div_iff₀ hden]
    nlinarith only [h1,h2,h3,hmargin]
  exact hratio.trans_le (cyclicRatio_le_constant hp ht)

/-- An affine supporting line for the singleton norm and a uniform pair cap
give a one-dimensional interval bound for the cyclic quotient. -/
theorem cyclicRatio_upper_from_affine {p t K alpha beta CL BU : ℝ}
    (hp : 1 < p) (ht : t ∈ Set.Icc (1/2 : ℝ) 2) (hK : 1/2 ≤ K)
    (hA : alpha*t+beta ≤ cyclicA p t) (hC : CL ≤ (3 : ℝ)^(1/p))
    (hB : cyclicB p t ≤ BU)
    (hmargin : 3*K*BU ≤ (6*K-3)*(alpha*t+beta)+CL*(2-t)) :
    cyclicRatio p t ≤ K := by
  have hden := cyclic_denominator_pos hp (show 0 ≤ t by linarith [ht.1])
  have h1 := mul_le_mul_of_nonneg_left hA (show 0 ≤ 6*K-3 by linarith)
  have h2 := mul_le_mul_of_nonneg_right hC (show 0 ≤ 2-t by linarith [ht.2])
  have h3 := mul_le_mul_of_nonneg_left hB (show 0 ≤ 3*K by linarith)
  rw [cyclicRatio,abs_of_nonneg (show 0 ≤ 2-t by linarith [ht.2]),div_le_iff₀ hden]
  nlinarith only [h1,h2,h3,hmargin]

theorem cyclicConstant_upper_of_ratios {p K : ℝ} (hp : 1 < p)
    (h : ∀ t ∈ Set.Icc (1/2 : ℝ) 2, cyclicRatio p t ≤ K) :
    cyclicConstant p ≤ K := by
  obtain ⟨t,ht,he⟩ := cyclic_maximum_attained hp
  rw [← he]
  exact h t ht

theorem cyclicA_cap_from_power {p a t C : ℝ}
    (hp : 0 < p) (ha : 0 ≤ a) (hap : a ≤ p)
    (ht : 0 ≤ t) (htC : t ≤ C) (hC : 1 ≤ C)
    (hbudget : t^a+2 ≤ C^a) : cyclicA p t ≤ C := by
  rw [cyclicA_eq_norm ht]
  apply norm_cap_power_sum hp ha hap (by linarith)
  · intro i; fin_cases i <;> simp [abs_of_nonneg ht] <;> linarith
  · simp [Fin.sum_univ_three,abs_of_nonneg ht]
    nlinarith only [hbudget]

theorem cyclicB_cap_from_power {p a t H C : ℝ}
    (hp : 0 < p) (ha : 0 ≤ a) (hap : a ≤ p)
    (hH : 0 ≤ H) (hHC : H ≤ C) (hC : 2 ≤ C) (ht : |1-t| ≤ H)
    (hbudget : (2 : ℝ)^a+2*H^a ≤ C^a) : cyclicB p t ≤ C := by
  rw [cyclicB_eq_norm]
  apply norm_cap_power_sum hp ha hap (by linarith)
  · intro i; fin_cases i <;> simp <;> linarith
  · have htail := Real.rpow_le_rpow (abs_nonneg (1-t)) ht ha
    simp [Fin.sum_univ_three]
    nlinarith only [htail,hbudget]

end HlawkaSchatten.DiagonalCutoff4
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000
set_option exponentiation.threshold 40000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalRealBundle
namespace HlawkaSchatten.DiagonalCutoff4
abbrev Matrix3 := Fin 3 → Fin 3 → ℝ
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open scoped BigOperators
namespace HlawkaSchatten.MiddlePrimal

abbrev PositiveOrdered (p k A d : ℝ) (Y : Matrix3)
    (o : Fin 3 → Fin 3 → Fin 3) : Prop :=
  OrderedChart p k A d Y o (fun _ _ => true) ∧ ∀ i,o i 0=i

abbrev SmallPairTails (rho : ℝ) (Y : Matrix3) : Prop :=
  ∀ i j : Fin 3, i≠j → pair Y i j≤rho*pair Y i i
theorem positive_chart_conjugate {p k A d : ℝ} {Y : Matrix3} {o : Fin 3 → Fin 3 → Fin 3}
    (hY : PositiveOrdered p k A d Y o) (r : Equiv.Perm (Fin 3)) :
    PositiveOrdered p k A d (transform r r (fun _ => true) Y) (fun i j => r.symm (o (r i) j)) := by
  constructor
  · simpa only [beq_self_eq_true] using orderedChart_transform hY.1 r r (fun _ => true)
  · intro i; change r.symm (o (r i) 0) = i; rw [hY.2,r.symm_apply_apply]

theorem rawFrame_weaken_cap {p k A B : ℝ} {X : Matrix3} (hX : RawFrame p k A X)
    (h : A≤B) : RawFrame p k B X :=
  ⟨hX.sum,hX.row_total,hX.total_one,hX.total_cap.trans h,hX.linear_failure⟩

theorem positive_chart_eight_orders {p k A d : ℝ} {Y : Matrix3} {o : Fin 3 → Fin 3 → Fin 3}
    (hY : PositiveOrdered p k A d Y o) :
    ∃ b : Fin 3 → Bool, o = fun i =>
      ![if b 0 then ![0,2,1] else ![0,1,2],
        if b 1 then ![1,2,0] else ![1,0,2],
        if b 2 then ![2,1,0] else ![2,0,1]] i := by
  rcases permutation_main_0 (o 0) (hY.1.permutation 0) (hY.2 0) with h₀ | h₀ <;>
    rcases permutation_main_1 (o 1) (hY.1.permutation 1) (hY.2 1) with h₁ | h₁ <;>
    rcases permutation_main_2 (o 2) (hY.1.permutation 2) (hY.2 2) with h₂ | h₂
  · exact ⟨![false,false,false],by funext i; fin_cases i <;> assumption⟩
  · exact ⟨![false,false,true],by funext i; fin_cases i <;> assumption⟩
  · exact ⟨![false,true,false],by funext i; fin_cases i <;> assumption⟩
  · exact ⟨![false,true,true],by funext i; fin_cases i <;> assumption⟩
  · exact ⟨![true,false,false],by funext i; fin_cases i <;> assumption⟩
  · exact ⟨![true,false,true],by funext i; fin_cases i <;> assumption⟩
  · exact ⟨![true,true,false],by funext i; fin_cases i <;> assumption⟩
  · exact ⟨![true,true,true],by funext i; fin_cases i <;> assumption⟩


noncomputable def averageOffDiagonal (X : Matrix3) : ℝ :=
  (X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) / 6

theorem averageOffDiagonal_transform (e : Equiv.Perm (Fin 3)) (X : Matrix3) :
    averageOffDiagonal (transform e e (fun _ => true) X)=averageOffDiagonal X := by
  have form (Y : Matrix3) : averageOffDiagonal Y=(∑ i,∑ j,if i=j then (0:ℝ) else Y i j)/6 := by
    simp only [averageOffDiagonal,Fin.sum_univ_three]
    norm_num [Fin.ext_iff]
    ring
  rw [form,form]
  congr 1
  calc
    (∑ i,∑ j,if i=j then (0:ℝ) else transform e e (fun _ => true) X i j) =
        ∑ i,∑ j,if e i=e j then (0:ℝ) else X (e i) (e j) := by
      simp only [transform,signValue,if_true,one_mul,e.injective.eq_iff]
    _ = ∑ i,∑ j,if e i=j then (0:ℝ) else X (e i) j := by
      apply Finset.sum_congr rfl
      intro i _
      exact Equiv.sum_comp e (fun j => if e i=j then (0:ℝ) else X (e i) j)
    _ = _ := Equiv.sum_comp e (fun i => ∑ j,if i=j then (0:ℝ) else X i j)

theorem orderedChart_weaken_frame {p k A d lowerK upperA : ℝ} {X : Matrix3}
    {o : Fin 3 → Fin 3 → Fin 3} {s : Fin 3 → Fin 3 → Bool} (hp : 1≤p)
    (h : OrderedChart p k A d X o s) (hk : lowerK≤k) (hq : A≤upperA) :
    OrderedChart p lowerK upperA d X o s :=
  ⟨rawFrame_weaken_cap (rawFrame_weaken_k hp h.raw hk) hq, h.permutation, h.main, h.ordered⟩

noncomputable def affineFrameK (a k slope p : ℝ) : ℝ := k+slope*(1/a-1/p)

noncomputable def affineFrameA (a q slope p : ℝ) : ℝ := 3*(q-slope*(1/a-1/p))

theorem orderedChart_affine_at_left {a b p k q d ks qs : ℝ} {X : Matrix3}
    {o : Fin 3 → Fin 3 → Fin 3} {s : Fin 3 → Fin 3 → Bool} (ha : 1≤a)
    (hab : a≤b) (hbp : b≤p) (hk : 0≤ks) (hq : 0≤qs)
    (h : OrderedChart p (affineFrameK a k ks p) (affineFrameA a q qs p) d X o s) :
    OrderedChart p (affineFrameK a k ks b) (affineFrameA a q qs b) d X o s := by
  have hInv := one_div_le_one_div_of_le (show 0<b by linarith only [ha,hab]) hbp
  have hΔ := sub_le_sub_left hInv (1/a)
  have hK := mul_le_mul_of_nonneg_left hΔ hk
  have hA := mul_le_mul_of_nonneg_left hΔ hq
  apply orderedChart_weaken_frame (ha.trans (hab.trans hbp)) h
  · unfold affineFrameK
    linarith only [hK]
  · unfold affineFrameA
    linarith only [hA]


end HlawkaSchatten.MiddlePrimal

open HlawkaSchatten.DiagonalCutoff4

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

def upperFrameOrders : Fin 8 → Fin 3 → Fin 3 → Fin 3 := ![
  ![![0,1,2],![1,0,2],![2,0,1]], ![![0,1,2],![1,0,2],![2,1,0]],
  ![![0,1,2],![1,2,0],![2,0,1]], ![![0,1,2],![1,2,0],![2,1,0]],
  ![![0,2,1],![1,0,2],![2,0,1]], ![![0,2,1],![1,0,2],![2,1,0]],
  ![![0,2,1],![1,2,0],![2,0,1]], ![![0,2,1],![1,2,0],![2,1,0]]]

private theorem has_upper_frame_order : ∀ b : Fin 3 → Bool, ∃ i : Fin 8, upperFrameOrders i =
    fun j => ![if b 0 then ![0,2,1] else ![0,1,2],
      if b 1 then ![1,2,0] else ![1,0,2],
      if b 2 then ![2,1,0] else ![2,0,1]] j := by
  decide +kernel

theorem upperFrameOrders_complete {p k A d : ℝ} {X : Matrix3}
    {o : Fin 3 → Fin 3 → Fin 3} (hX : PositiveOrdered p k A d X o) :
    ∃ i : Fin 8, upperFrameOrders i=o := by
  obtain ⟨b,hb⟩ := positive_chart_eight_orders hX
  obtain ⟨i,hi⟩ := has_upper_frame_order b
  exact ⟨i,hi.trans hb.symm⟩


end HlawkaSchatten.MiddlePrimal

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false

namespace HlawkaSchatten.DiagonalCutoff4
theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560000 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(2081/640 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p0 p hpa hpb 0 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560001 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(2081/640 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p0 p hpa hpb 1 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560002 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(2081/640 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p0 p hpa hpb 2 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560003 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(2081/640 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p0 p hpa hpb 3 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560010 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(521/160 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p1 p hpa hpb 0 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560011 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(521/160 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p1 p hpa hpb 1 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560012 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(521/160 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p1 p hpa hpb 2 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560020 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(521/160 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,2,1],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p2 p hpa hpb 0 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560021 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(521/160 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,2,1],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p2 p hpa hpb 1 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560022 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(521/160 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,2,1],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p2 p hpa hpb 2 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560030 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(521/160 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,2,1],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r6 p hpa hpb 0 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560040 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(261/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 0 + (-7/80 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p4 p hpa hpb 0 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560041 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(261/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p4 p hpa hpb 1 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560042 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(261/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p4 p hpa hpb 2 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560050 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(261/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p5 p hpa hpb 0 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560051 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(261/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p5 p hpa hpb 1 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560052 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(261/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p5 p hpa hpb 2 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560060 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(261/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,2,1],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p6 p hpa hpb 0 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560061 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(261/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,2,1],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p6 p hpa hpb 1 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560070 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(131/40 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 0 + (-7/80 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p7 p hpa hpb 0 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560071 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(131/40 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 0 + (-7/80 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p7 p hpa hpb 1 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560080 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(131/40 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 0 + (-7/80 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p8 p hpa hpb 0 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560081 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(131/40 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,2,1],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p8 p hpa hpb 1 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560090 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(131/40 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,2,1],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r16 p hpa hpb 0 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560100 (p : ℝ) (hpa : (2081/640 : ℝ)≤p) (hpb : p≤(1041/320 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (3196452247/2705300000 : ℝ) (3062994999/1352650000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p10 p hpa hpb 0 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560101 (p : ℝ) (hpa : (2081/640 : ℝ)≤p) (hpb : p≤(1041/320 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (3196452247/2705300000 : ℝ) (3062994999/1352650000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p10 p hpa hpb 1 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560102 (p : ℝ) (hpa : (2081/640 : ℝ)≤p) (hpb : p≤(1041/320 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (3196452247/2705300000 : ℝ) (3062994999/1352650000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p10 p hpa hpb 2 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560110 (p : ℝ) (hpa : (2081/640 : ℝ)≤p) (hpb : p≤(1041/320 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (3196452247/2705300000 : ℝ) (3062994999/1352650000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p11 p hpa hpb 0 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560120 (p : ℝ) (hpa : (1041/320 : ℝ)≤p) (hpb : p≤(2083/640 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (1599753767/1353300000 : ℝ) (510469613/225550000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p12 p hpa hpb 0 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560121 (p : ℝ) (hpa : (1041/320 : ℝ)≤p) (hpb : p≤(2083/640 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (1599753767/1353300000 : ℝ) (510469613/225550000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p12 p hpa hpb 1 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560122 (p : ℝ) (hpa : (1041/320 : ℝ)≤p) (hpb : p≤(2083/640 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (1599753767/1353300000 : ℝ) (510469613/225550000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p12 p hpa hpb 2 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560130 (p : ℝ) (hpa : (1041/320 : ℝ)≤p) (hpb : p≤(2083/640 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (1599753767/1353300000 : ℝ) (510469613/225550000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p13 p hpa hpb 0 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560140 (p : ℝ) (hpa : (2083/640 : ℝ)≤p) (hpb : p≤(521/160 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (3202562821/2707900000 : ℝ) (3062640357/1353950000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p14 p hpa hpb 0 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560141 (p : ℝ) (hpa : (2083/640 : ℝ)≤p) (hpb : p≤(521/160 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (3202562821/2707900000 : ℝ) (3062640357/1353950000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p14 p hpa hpb 1 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560142 (p : ℝ) (hpa : (2083/640 : ℝ)≤p) (hpb : p≤(521/160 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (3202562821/2707900000 : ℝ) (3062640357/1353950000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p14 p hpa hpb 2 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560150 (p : ℝ) (hpa : (2083/640 : ℝ)≤p) (hpb : p≤(521/160 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (3202562821/2707900000 : ℝ) (3062640357/1353950000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p15 p hpa hpb 0 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560160 (p : ℝ) (hpa : (521/160 : ℝ)≤p) (hpb : p≤(417/128 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (801404527/677300000 : ℝ) (765615759/338650000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p16 p hpa hpb 0 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560161 (p : ℝ) (hpa : (521/160 : ℝ)≤p) (hpb : p≤(417/128 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (801404527/677300000 : ℝ) (765615759/338650000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p16 p hpa hpb 1 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560162 (p : ℝ) (hpa : (521/160 : ℝ)≤p) (hpb : p≤(417/128 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (801404527/677300000 : ℝ) (765615759/338650000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p16 p hpa hpb 2 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560170 (p : ℝ) (hpa : (521/160 : ℝ)≤p) (hpb : p≤(417/128 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (801404527/677300000 : ℝ) (765615759/338650000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p17 p hpa hpb 0 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560180 (p : ℝ) (hpa : (521/160 : ℝ)≤p) (hpb : p≤(261/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (801404527/677300000 : ℝ) (765615759/338650000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p18 p hpa hpb 0 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560181 (p : ℝ) (hpa : (521/160 : ℝ)≤p) (hpb : p≤(261/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (801404527/677300000 : ℝ) (765615759/338650000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p18 p hpa hpb 1 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560182 (p : ℝ) (hpa : (521/160 : ℝ)≤p) (hpb : p≤(261/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (801404527/677300000 : ℝ) (765615759/338650000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p18 p hpa hpb 2 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560190 (p : ℝ) (hpa : (521/160 : ℝ)≤p) (hpb : p≤(261/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (801404527/677300000 : ℝ) (765615759/338650000 : ℝ) (71317/100000 : ℝ)
      X ![![0,2,1],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p19 p hpa hpb 0 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560191 (p : ℝ) (hpa : (521/160 : ℝ)≤p) (hpb : p≤(261/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (801404527/677300000 : ℝ) (765615759/338650000 : ℝ) (71317/100000 : ℝ)
      X ![![0,2,1],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p19 p hpa hpb 1 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560192 (p : ℝ) (hpa : (521/160 : ℝ)≤p) (hpb : p≤(261/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (801404527/677300000 : ℝ) (765615759/338650000 : ℝ) (71317/100000 : ℝ)
      X ![![0,2,1],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p19 p hpa hpb 2 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560200 (p : ℝ) (hpa : (521/160 : ℝ)≤p) (hpb : p≤(261/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (801404527/677300000 : ℝ) (765615759/338650000 : ℝ) (71317/100000 : ℝ)
      X ![![0,2,1],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r28 p hpa hpb 0 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560210 (p : ℝ) (hpa : (417/128 : ℝ)≤p) (hpb : p≤(1043/320 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (641734679/542100000 : ℝ) (204152381/90350000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p21 p hpa hpb 0 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560211 (p : ℝ) (hpa : (417/128 : ℝ)≤p) (hpb : p≤(1043/320 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (641734679/542100000 : ℝ) (204152381/90350000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p21 p hpa hpb 1 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560212 (p : ℝ) (hpa : (417/128 : ℝ)≤p) (hpb : p≤(1043/320 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (641734679/542100000 : ℝ) (204152381/90350000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p21 p hpa hpb 2 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560213 (p : ℝ) (hpa : (417/128 : ℝ)≤p) (hpb : p≤(1043/320 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (641734679/542100000 : ℝ) (204152381/90350000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p21 p hpa hpb 3 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560220 (p : ℝ) (hpa : (1043/320 : ℝ)≤p) (hpb : p≤(2087/640 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (1605864341/1355900000 : ℝ) (1531054197/677950000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p22 p hpa hpb 0 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560221 (p : ℝ) (hpa : (1043/320 : ℝ)≤p) (hpb : p≤(2087/640 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (1605864341/1355900000 : ℝ) (1531054197/677950000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p22 p hpa hpb 1 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560222 (p : ℝ) (hpa : (1043/320 : ℝ)≤p) (hpb : p≤(2087/640 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (1605864341/1355900000 : ℝ) (1531054197/677950000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p22 p hpa hpb 2 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560230 (p : ℝ) (hpa : (1043/320 : ℝ)≤p) (hpb : p≤(2087/640 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (1605864341/1355900000 : ℝ) (1531054197/677950000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p23 p hpa hpb 0 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560240 (p : ℝ) (hpa : (2087/640 : ℝ)≤p) (hpb : p≤(261/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (3214783969/2713100000 : ℝ) (3061931073/1356550000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p24 p hpa hpb 0 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560241 (p : ℝ) (hpa : (2087/640 : ℝ)≤p) (hpb : p≤(261/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (3214783969/2713100000 : ℝ) (3061931073/1356550000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p24 p hpa hpb 1 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560242 (p : ℝ) (hpa : (2087/640 : ℝ)≤p) (hpb : p≤(261/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (3214783969/2713100000 : ℝ) (3061931073/1356550000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p24 p hpa hpb 2 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560243 (p : ℝ) (hpa : (2087/640 : ℝ)≤p) (hpb : p≤(261/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (3214783969/2713100000 : ℝ) (3061931073/1356550000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p24 p hpa hpb 3 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560250 (p : ℝ) (hpa : (261/80 : ℝ)≤p) (hpb : p≤(2089/640 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (402229907/339300000 : ℝ) (127573073/56550000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p25 p hpa hpb 0 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560251 (p : ℝ) (hpa : (261/80 : ℝ)≤p) (hpb : p≤(2089/640 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (402229907/339300000 : ℝ) (127573073/56550000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p25 p hpa hpb 1 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560252 (p : ℝ) (hpa : (261/80 : ℝ)≤p) (hpb : p≤(2089/640 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (402229907/339300000 : ℝ) (127573073/56550000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p25 p hpa hpb 2 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560253 (p : ℝ) (hpa : (261/80 : ℝ)≤p) (hpb : p≤(2089/640 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (402229907/339300000 : ℝ) (127573073/56550000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p25 p hpa hpb 3 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560260 (p : ℝ) (hpa : (261/80 : ℝ)≤p) (hpb : p≤(523/160 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (402229907/339300000 : ℝ) (127573073/56550000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p26 p hpa hpb 0 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560261 (p : ℝ) (hpa : (261/80 : ℝ)≤p) (hpb : p≤(523/160 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (402229907/339300000 : ℝ) (127573073/56550000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p26 p hpa hpb 1 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560262 (p : ℝ) (hpa : (261/80 : ℝ)≤p) (hpb : p≤(523/160 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (402229907/339300000 : ℝ) (127573073/56550000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p26 p hpa hpb 2 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560270 (p : ℝ) (hpa : (261/80 : ℝ)≤p) (hpb : p≤(523/160 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (402229907/339300000 : ℝ) (127573073/56550000 : ℝ) (71317/100000 : ℝ)
      X ![![0,2,1],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p27 p hpa hpb 0 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560271 (p : ℝ) (hpa : (261/80 : ℝ)≤p) (hpb : p≤(523/160 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (402229907/339300000 : ℝ) (127573073/56550000 : ℝ) (71317/100000 : ℝ)
      X ![![0,2,1],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p27 p hpa hpb 1 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560272 (p : ℝ) (hpa : (261/80 : ℝ)≤p) (hpb : p≤(523/160 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (402229907/339300000 : ℝ) (127573073/56550000 : ℝ) (71317/100000 : ℝ)
      X ![![0,2,1],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p27 p hpa hpb 2 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560280 (p : ℝ) (hpa : (261/80 : ℝ)≤p) (hpb : p≤(523/160 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (402229907/339300000 : ℝ) (127573073/56550000 : ℝ) (71317/100000 : ℝ)
      X ![![0,2,1],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r40 p hpa hpb 0 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560290 (p : ℝ) (hpa : (261/80 : ℝ)≤p) (hpb : p≤(131/40 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (402229907/339300000 : ℝ) (127573073/56550000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 0 + (-7/80 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p29 p hpa hpb 0 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560291 (p : ℝ) (hpa : (261/80 : ℝ)≤p) (hpb : p≤(131/40 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (402229907/339300000 : ℝ) (127573073/56550000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p29 p hpa hpb 1 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560292 (p : ℝ) (hpa : (261/80 : ℝ)≤p) (hpb : p≤(131/40 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (402229907/339300000 : ℝ) (127573073/56550000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p29 p hpa hpb 2 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560300 (p : ℝ) (hpa : (261/80 : ℝ)≤p) (hpb : p≤(131/40 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (402229907/339300000 : ℝ) (127573073/56550000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p30 p hpa hpb 0 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560301 (p : ℝ) (hpa : (261/80 : ℝ)≤p) (hpb : p≤(131/40 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (402229907/339300000 : ℝ) (127573073/56550000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p30 p hpa hpb 1 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560302 (p : ℝ) (hpa : (261/80 : ℝ)≤p) (hpb : p≤(131/40 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (402229907/339300000 : ℝ) (127573073/56550000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p30 p hpa hpb 2 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560310 (p : ℝ) (hpa : (261/80 : ℝ)≤p) (hpb : p≤(131/40 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (402229907/339300000 : ℝ) (127573073/56550000 : ℝ) (71317/100000 : ℝ)
      X ![![0,2,1],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p31 p hpa hpb 0 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560311 (p : ℝ) (hpa : (261/80 : ℝ)≤p) (hpb : p≤(131/40 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (402229907/339300000 : ℝ) (127573073/56550000 : ℝ) (71317/100000 : ℝ)
      X ![![0,2,1],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p31 p hpa hpb 1 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560320 (p : ℝ) (hpa : (2089/640 : ℝ)≤p) (hpb : p≤(209/64 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (3220894543/2715700000 : ℝ) (3061576431/1357850000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p32 p hpa hpb 0 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560321 (p : ℝ) (hpa : (2089/640 : ℝ)≤p) (hpb : p≤(209/64 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (3220894543/2715700000 : ℝ) (3061576431/1357850000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p32 p hpa hpb 1 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560322 (p : ℝ) (hpa : (2089/640 : ℝ)≤p) (hpb : p≤(209/64 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (3220894543/2715700000 : ℝ) (3061576431/1357850000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p32 p hpa hpb 2 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560323 (p : ℝ) (hpa : (2089/640 : ℝ)≤p) (hpb : p≤(209/64 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (3220894543/2715700000 : ℝ) (3061576431/1357850000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p32 p hpa hpb 3 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560330 (p : ℝ) (hpa : (209/64 : ℝ)≤p) (hpb : p≤(2091/640 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (16968157/14300000 : ℝ) (27830901/12350000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p33 p hpa hpb 0 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560331 (p : ℝ) (hpa : (209/64 : ℝ)≤p) (hpb : p≤(2091/640 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (16968157/14300000 : ℝ) (27830901/12350000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p33 p hpa hpb 1 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560332 (p : ℝ) (hpa : (209/64 : ℝ)≤p) (hpb : p≤(2091/640 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (16968157/14300000 : ℝ) (27830901/12350000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p33 p hpa hpb 2 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560333 (p : ℝ) (hpa : (209/64 : ℝ)≤p) (hpb : p≤(2091/640 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (16968157/14300000 : ℝ) (27830901/12350000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p33 p hpa hpb 3 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560340 (p : ℝ) (hpa : (2091/640 : ℝ)≤p) (hpb : p≤(523/160 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (3227005117/2718300000 : ℝ) (1020407263/453050000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p34 p hpa hpb 0 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560341 (p : ℝ) (hpa : (2091/640 : ℝ)≤p) (hpb : p≤(523/160 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (3227005117/2718300000 : ℝ) (1020407263/453050000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p34 p hpa hpb 1 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560342 (p : ℝ) (hpa : (2091/640 : ℝ)≤p) (hpb : p≤(523/160 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (3227005117/2718300000 : ℝ) (1020407263/453050000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p34 p hpa hpb 2 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560343 (p : ℝ) (hpa : (2091/640 : ℝ)≤p) (hpb : p≤(523/160 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (3227005117/2718300000 : ℝ) (1020407263/453050000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p34 p hpa hpb 3 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560350 (p : ℝ) (hpa : (523/160 : ℝ)≤p) (hpb : p≤(2093/640 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (807515101/679900000 : ℝ) (765261117/339950000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p35 p hpa hpb 0 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560351 (p : ℝ) (hpa : (523/160 : ℝ)≤p) (hpb : p≤(2093/640 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (807515101/679900000 : ℝ) (765261117/339950000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p35 p hpa hpb 1 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560352 (p : ℝ) (hpa : (523/160 : ℝ)≤p) (hpb : p≤(2093/640 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (807515101/679900000 : ℝ) (765261117/339950000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p35 p hpa hpb 2 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560353 (p : ℝ) (hpa : (523/160 : ℝ)≤p) (hpb : p≤(2093/640 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (807515101/679900000 : ℝ) (765261117/339950000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p35 p hpa hpb 3 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560360 (p : ℝ) (hpa : (523/160 : ℝ)≤p) (hpb : p≤(131/40 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (807515101/679900000 : ℝ) (765261117/339950000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p36 p hpa hpb 0 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560361 (p : ℝ) (hpa : (523/160 : ℝ)≤p) (hpb : p≤(131/40 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (807515101/679900000 : ℝ) (765261117/339950000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p36 p hpa hpb 1 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560362 (p : ℝ) (hpa : (523/160 : ℝ)≤p) (hpb : p≤(131/40 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (807515101/679900000 : ℝ) (765261117/339950000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p36 p hpa hpb 2 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560370 (p : ℝ) (hpa : (523/160 : ℝ)≤p) (hpb : p≤(131/40 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (807515101/679900000 : ℝ) (765261117/339950000 : ℝ) (71317/100000 : ℝ)
      X ![![0,2,1],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p37 p hpa hpb 0 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560371 (p : ℝ) (hpa : (523/160 : ℝ)≤p) (hpb : p≤(131/40 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (807515101/679900000 : ℝ) (765261117/339950000 : ℝ) (71317/100000 : ℝ)
      X ![![0,2,1],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p37 p hpa hpb 1 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560372 (p : ℝ) (hpa : (523/160 : ℝ)≤p) (hpb : p≤(131/40 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (807515101/679900000 : ℝ) (765261117/339950000 : ℝ) (71317/100000 : ℝ)
      X ![![0,2,1],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p37 p hpa hpb 2 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560380 (p : ℝ) (hpa : (523/160 : ℝ)≤p) (hpb : p≤(131/40 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (807515101/679900000 : ℝ) (765261117/339950000 : ℝ) (71317/100000 : ℝ)
      X ![![0,2,1],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r57 p hpa hpb 0 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560390 (p : ℝ) (hpa : (2093/640 : ℝ)≤p) (hpb : p≤(1047/320 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (248701207/209300000 : ℝ) (235451319/104650000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p39 p hpa hpb 0 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560391 (p : ℝ) (hpa : (2093/640 : ℝ)≤p) (hpb : p≤(1047/320 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (248701207/209300000 : ℝ) (235451319/104650000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p39 p hpa hpb 1 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560392 (p : ℝ) (hpa : (2093/640 : ℝ)≤p) (hpb : p≤(1047/320 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (248701207/209300000 : ℝ) (235451319/104650000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p39 p hpa hpb 2 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560393 (p : ℝ) (hpa : (2093/640 : ℝ)≤p) (hpb : p≤(1047/320 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (248701207/209300000 : ℝ) (235451319/104650000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p39 p hpa hpb 3 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560400 (p : ℝ) (hpa : (1047/320 : ℝ)≤p) (hpb : p≤(419/128 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (1618085489/1361100000 : ℝ) (510114971/226850000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p40 p hpa hpb 0 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560401 (p : ℝ) (hpa : (1047/320 : ℝ)≤p) (hpb : p≤(419/128 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (1618085489/1361100000 : ℝ) (510114971/226850000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p40 p hpa hpb 1 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560402 (p : ℝ) (hpa : (1047/320 : ℝ)≤p) (hpb : p≤(419/128 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (1618085489/1361100000 : ℝ) (510114971/226850000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p40 p hpa hpb 2 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560403 (p : ℝ) (hpa : (1047/320 : ℝ)≤p) (hpb : p≤(419/128 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (1618085489/1361100000 : ℝ) (510114971/226850000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p40 p hpa hpb 3 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560410 (p : ℝ) (hpa : (419/128 : ℝ)≤p) (hpb : p≤(131/40 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (647845253/544700000 : ℝ) (612102501/272350000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p41 p hpa hpb 0 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560411 (p : ℝ) (hpa : (419/128 : ℝ)≤p) (hpb : p≤(131/40 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (647845253/544700000 : ℝ) (612102501/272350000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p41 p hpa hpb 1 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560412 (p : ℝ) (hpa : (419/128 : ℝ)≤p) (hpb : p≤(131/40 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (647845253/544700000 : ℝ) (612102501/272350000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p41 p hpa hpb 2 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560413 (p : ℝ) (hpa : (419/128 : ℝ)≤p) (hpb : p≤(131/40 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (647845253/544700000 : ℝ) (612102501/272350000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p41 p hpa hpb 3 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560420 (p : ℝ) (hpa : (131/40 : ℝ)≤p) (hpb : p≤(2097/640 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (202642597/170300000 : ℝ) (191270949/85150000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p42 p hpa hpb 0 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560421 (p : ℝ) (hpa : (131/40 : ℝ)≤p) (hpb : p≤(2097/640 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (202642597/170300000 : ℝ) (191270949/85150000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p42 p hpa hpb 1 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560422 (p : ℝ) (hpa : (131/40 : ℝ)≤p) (hpb : p≤(2097/640 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (202642597/170300000 : ℝ) (191270949/85150000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p42 p hpa hpb 2 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560423 (p : ℝ) (hpa : (131/40 : ℝ)≤p) (hpb : p≤(2097/640 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (202642597/170300000 : ℝ) (191270949/85150000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p42 p hpa hpb 3 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560430 (p : ℝ) (hpa : (131/40 : ℝ)≤p) (hpb : p≤(105/32 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (202642597/170300000 : ℝ) (191270949/85150000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p43 p hpa hpb 0 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560431 (p : ℝ) (hpa : (131/40 : ℝ)≤p) (hpb : p≤(105/32 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (202642597/170300000 : ℝ) (191270949/85150000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p43 p hpa hpb 1 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560432 (p : ℝ) (hpa : (131/40 : ℝ)≤p) (hpb : p≤(105/32 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (202642597/170300000 : ℝ) (191270949/85150000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p43 p hpa hpb 2 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560440 (p : ℝ) (hpa : (131/40 : ℝ)≤p) (hpb : p≤(105/32 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (202642597/170300000 : ℝ) (191270949/85150000 : ℝ) (71317/100000 : ℝ)
      X ![![0,2,1],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p44 p hpa hpb 0 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560441 (p : ℝ) (hpa : (131/40 : ℝ)≤p) (hpb : p≤(105/32 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (202642597/170300000 : ℝ) (191270949/85150000 : ℝ) (71317/100000 : ℝ)
      X ![![0,2,1],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p44 p hpa hpb 1 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560442 (p : ℝ) (hpa : (131/40 : ℝ)≤p) (hpb : p≤(105/32 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (202642597/170300000 : ℝ) (191270949/85150000 : ℝ) (71317/100000 : ℝ)
      X ![![0,2,1],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p44 p hpa hpb 2 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560450 (p : ℝ) (hpa : (131/40 : ℝ)≤p) (hpb : p≤(105/32 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (202642597/170300000 : ℝ) (191270949/85150000 : ℝ) (71317/100000 : ℝ)
      X ![![0,2,1],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r70 p hpa hpb 0 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560460 (p : ℝ) (hpa : (131/40 : ℝ)≤p) (hpb : p≤(263/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (202642597/170300000 : ℝ) (191270949/85150000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 0 + (-7/80 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p46 p hpa hpb 0 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560461 (p : ℝ) (hpa : (131/40 : ℝ)≤p) (hpb : p≤(263/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (202642597/170300000 : ℝ) (191270949/85150000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p46 p hpa hpb 1 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560462 (p : ℝ) (hpa : (131/40 : ℝ)≤p) (hpb : p≤(263/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (202642597/170300000 : ℝ) (191270949/85150000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p46 p hpa hpb 2 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560470 (p : ℝ) (hpa : (131/40 : ℝ)≤p) (hpb : p≤(263/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (202642597/170300000 : ℝ) (191270949/85150000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p47 p hpa hpb 0 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560471 (p : ℝ) (hpa : (131/40 : ℝ)≤p) (hpb : p≤(263/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (202642597/170300000 : ℝ) (191270949/85150000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p47 p hpa hpb 1 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560472 (p : ℝ) (hpa : (131/40 : ℝ)≤p) (hpb : p≤(263/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (202642597/170300000 : ℝ) (191270949/85150000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p47 p hpa hpb 2 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560480 (p : ℝ) (hpa : (131/40 : ℝ)≤p) (hpb : p≤(263/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (202642597/170300000 : ℝ) (191270949/85150000 : ℝ) (71317/100000 : ℝ)
      X ![![0,2,1],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p48 p hpa hpb 0 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560481 (p : ℝ) (hpa : (131/40 : ℝ)≤p) (hpb : p≤(263/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (202642597/170300000 : ℝ) (191270949/85150000 : ℝ) (71317/100000 : ℝ)
      X ![![0,2,1],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p48 p hpa hpb 1 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560490 (p : ℝ) (hpa : (131/40 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (202642597/170300000 : ℝ) (191270949/85150000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 0 + (-7/80 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p49 p hpa hpb 0 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560491 (p : ℝ) (hpa : (131/40 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (202642597/170300000 : ℝ) (191270949/85150000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 0 + (-7/80 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p49 p hpa hpb 1 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560500 (p : ℝ) (hpa : (131/40 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (202642597/170300000 : ℝ) (191270949/85150000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 0 + (-7/80 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p50 p hpa hpb 0 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560501 (p : ℝ) (hpa : (131/40 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (202642597/170300000 : ℝ) (191270949/85150000 : ℝ) (71317/100000 : ℝ)
      X ![![0,2,1],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p50 p hpa hpb 1 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560510 (p : ℝ) (hpa : (131/40 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (202642597/170300000 : ℝ) (191270949/85150000 : ℝ) (71317/100000 : ℝ)
      X ![![0,2,1],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r79 p hpa hpb 0 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560520 (p : ℝ) (hpa : (2097/640 : ℝ)≤p) (hpb : p≤(1049/320 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (3245336839/2726100000 : ℝ) (1020052621/454350000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p52 p hpa hpb 0 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560521 (p : ℝ) (hpa : (2097/640 : ℝ)≤p) (hpb : p≤(1049/320 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (3245336839/2726100000 : ℝ) (1020052621/454350000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p52 p hpa hpb 1 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560522 (p : ℝ) (hpa : (2097/640 : ℝ)≤p) (hpb : p≤(1049/320 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (3245336839/2726100000 : ℝ) (1020052621/454350000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p52 p hpa hpb 2 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560523 (p : ℝ) (hpa : (2097/640 : ℝ)≤p) (hpb : p≤(1049/320 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (3245336839/2726100000 : ℝ) (1020052621/454350000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p52 p hpa hpb 3 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560530 (p : ℝ) (hpa : (1049/320 : ℝ)≤p) (hpb : p≤(2099/640 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (1624196063/1363700000 : ℝ) (1529990271/681850000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p53 p hpa hpb 0 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560531 (p : ℝ) (hpa : (1049/320 : ℝ)≤p) (hpb : p≤(2099/640 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (1624196063/1363700000 : ℝ) (1529990271/681850000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p53 p hpa hpb 1 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560532 (p : ℝ) (hpa : (1049/320 : ℝ)≤p) (hpb : p≤(2099/640 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (1624196063/1363700000 : ℝ) (1529990271/681850000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p53 p hpa hpb 2 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560533 (p : ℝ) (hpa : (1049/320 : ℝ)≤p) (hpb : p≤(2099/640 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (1624196063/1363700000 : ℝ) (1529990271/681850000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p53 p hpa hpb 3 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560540 (p : ℝ) (hpa : (2099/640 : ℝ)≤p) (hpb : p≤(105/32 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (3251447413/2728700000 : ℝ) (3059803221/1364350000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p54 p hpa hpb 0 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560541 (p : ℝ) (hpa : (2099/640 : ℝ)≤p) (hpb : p≤(105/32 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (3251447413/2728700000 : ℝ) (3059803221/1364350000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p54 p hpa hpb 1 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560542 (p : ℝ) (hpa : (2099/640 : ℝ)≤p) (hpb : p≤(105/32 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (3251447413/2728700000 : ℝ) (3059803221/1364350000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p54 p hpa hpb 2 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560543 (p : ℝ) (hpa : (2099/640 : ℝ)≤p) (hpb : p≤(105/32 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (3251447413/2728700000 : ℝ) (3059803221/1364350000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p54 p hpa hpb 3 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560550 (p : ℝ) (hpa : (105/32 : ℝ)≤p) (hpb : p≤(2101/640 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (32545027/27300000 : ℝ) (10198753/4550000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p55 p hpa hpb 0 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560551 (p : ℝ) (hpa : (105/32 : ℝ)≤p) (hpb : p≤(2101/640 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (32545027/27300000 : ℝ) (10198753/4550000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p55 p hpa hpb 1 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560552 (p : ℝ) (hpa : (105/32 : ℝ)≤p) (hpb : p≤(2101/640 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (32545027/27300000 : ℝ) (10198753/4550000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p55 p hpa hpb 2 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560553 (p : ℝ) (hpa : (105/32 : ℝ)≤p) (hpb : p≤(2101/640 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (32545027/27300000 : ℝ) (10198753/4550000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p55 p hpa hpb 3 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560560 (p : ℝ) (hpa : (105/32 : ℝ)≤p) (hpb : p≤(263/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (32545027/27300000 : ℝ) (10198753/4550000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p56 p hpa hpb 0 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560561 (p : ℝ) (hpa : (105/32 : ℝ)≤p) (hpb : p≤(263/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (32545027/27300000 : ℝ) (10198753/4550000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p56 p hpa hpb 1 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560562 (p : ℝ) (hpa : (105/32 : ℝ)≤p) (hpb : p≤(263/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (32545027/27300000 : ℝ) (10198753/4550000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p56 p hpa hpb 2 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560570 (p : ℝ) (hpa : (105/32 : ℝ)≤p) (hpb : p≤(263/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (32545027/27300000 : ℝ) (10198753/4550000 : ℝ) (71317/100000 : ℝ)
      X ![![0,2,1],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p57 p hpa hpb 0 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560571 (p : ℝ) (hpa : (105/32 : ℝ)≤p) (hpb : p≤(263/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (32545027/27300000 : ℝ) (10198753/4550000 : ℝ) (71317/100000 : ℝ)
      X ![![0,2,1],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p57 p hpa hpb 1 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560572 (p : ℝ) (hpa : (105/32 : ℝ)≤p) (hpb : p≤(263/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (32545027/27300000 : ℝ) (10198753/4550000 : ℝ) (71317/100000 : ℝ)
      X ![![0,2,1],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p57 p hpa hpb 2 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560580 (p : ℝ) (hpa : (105/32 : ℝ)≤p) (hpb : p≤(263/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (32545027/27300000 : ℝ) (10198753/4550000 : ℝ) (71317/100000 : ℝ)
      X ![![0,2,1],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r92 p hpa hpb 0 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560590 (p : ℝ) (hpa : (2101/640 : ℝ)≤p) (hpb : p≤(1051/320 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (3257557987/2731300000 : ℝ) (278131689/124150000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p59 p hpa hpb 0 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560591 (p : ℝ) (hpa : (2101/640 : ℝ)≤p) (hpb : p≤(1051/320 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (3257557987/2731300000 : ℝ) (278131689/124150000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p59 p hpa hpb 1 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560592 (p : ℝ) (hpa : (2101/640 : ℝ)≤p) (hpb : p≤(1051/320 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (3257557987/2731300000 : ℝ) (278131689/124150000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p59 p hpa hpb 2 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560593 (p : ℝ) (hpa : (2101/640 : ℝ)≤p) (hpb : p≤(1051/320 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (3257557987/2731300000 : ℝ) (278131689/124150000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p59 p hpa hpb 3 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560600 (p : ℝ) (hpa : (1051/320 : ℝ)≤p) (hpb : p≤(2103/640 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (1630306637/1366300000 : ℝ) (1529635629/683150000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p60 p hpa hpb 0 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560601 (p : ℝ) (hpa : (1051/320 : ℝ)≤p) (hpb : p≤(2103/640 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (1630306637/1366300000 : ℝ) (1529635629/683150000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p60 p hpa hpb 1 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560602 (p : ℝ) (hpa : (1051/320 : ℝ)≤p) (hpb : p≤(2103/640 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (1630306637/1366300000 : ℝ) (1529635629/683150000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p60 p hpa hpb 2 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560603 (p : ℝ) (hpa : (1051/320 : ℝ)≤p) (hpb : p≤(2103/640 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (1630306637/1366300000 : ℝ) (1529635629/683150000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p60 p hpa hpb 3 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560610 (p : ℝ) (hpa : (2103/640 : ℝ)≤p) (hpb : p≤(263/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (3263668561/2733900000 : ℝ) (1019697979/455650000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p61 p hpa hpb 0 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560611 (p : ℝ) (hpa : (2103/640 : ℝ)≤p) (hpb : p≤(263/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (3263668561/2733900000 : ℝ) (1019697979/455650000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p61 p hpa hpb 1 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560612 (p : ℝ) (hpa : (2103/640 : ℝ)≤p) (hpb : p≤(263/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (3263668561/2733900000 : ℝ) (1019697979/455650000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p61 p hpa hpb 2 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560613 (p : ℝ) (hpa : (2103/640 : ℝ)≤p) (hpb : p≤(263/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (3263668561/2733900000 : ℝ) (1019697979/455650000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p61 p hpa hpb 3 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560620 (p : ℝ) (hpa : (263/80 : ℝ)≤p) (hpb : p≤(421/128 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (408340481/341900000 : ℝ) (382364577/170950000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p62 p hpa hpb 0 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560621 (p : ℝ) (hpa : (263/80 : ℝ)≤p) (hpb : p≤(421/128 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (408340481/341900000 : ℝ) (382364577/170950000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p62 p hpa hpb 1 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560622 (p : ℝ) (hpa : (263/80 : ℝ)≤p) (hpb : p≤(421/128 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (408340481/341900000 : ℝ) (382364577/170950000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p62 p hpa hpb 2 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560623 (p : ℝ) (hpa : (263/80 : ℝ)≤p) (hpb : p≤(421/128 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (408340481/341900000 : ℝ) (382364577/170950000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p62 p hpa hpb 3 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560630 (p : ℝ) (hpa : (263/80 : ℝ)≤p) (hpb : p≤(527/160 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (408340481/341900000 : ℝ) (382364577/170950000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p63 p hpa hpb 0 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560631 (p : ℝ) (hpa : (263/80 : ℝ)≤p) (hpb : p≤(527/160 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (408340481/341900000 : ℝ) (382364577/170950000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p63 p hpa hpb 1 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560640 (p : ℝ) (hpa : (263/80 : ℝ)≤p) (hpb : p≤(527/160 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (408340481/341900000 : ℝ) (382364577/170950000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p64 p hpa hpb 0 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560641 (p : ℝ) (hpa : (263/80 : ℝ)≤p) (hpb : p≤(527/160 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (408340481/341900000 : ℝ) (382364577/170950000 : ℝ) (71317/100000 : ℝ)
      X ![![0,2,1],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p64 p hpa hpb 1 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560642 (p : ℝ) (hpa : (263/80 : ℝ)≤p) (hpb : p≤(527/160 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (408340481/341900000 : ℝ) (382364577/170950000 : ℝ) (71317/100000 : ℝ)
      X ![![0,2,1],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p64 p hpa hpb 2 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560650 (p : ℝ) (hpa : (263/80 : ℝ)≤p) (hpb : p≤(527/160 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (408340481/341900000 : ℝ) (382364577/170950000 : ℝ) (71317/100000 : ℝ)
      X ![![0,2,1],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p65 p hpa hpb 0 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560651 (p : ℝ) (hpa : (263/80 : ℝ)≤p) (hpb : p≤(527/160 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (408340481/341900000 : ℝ) (382364577/170950000 : ℝ) (71317/100000 : ℝ)
      X ![![0,2,1],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p65 p hpa hpb 1 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560660 (p : ℝ) (hpa : (263/80 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (408340481/341900000 : ℝ) (382364577/170950000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 0 + (-7/80 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p66 p hpa hpb 0 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560661 (p : ℝ) (hpa : (263/80 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (408340481/341900000 : ℝ) (382364577/170950000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p66 p hpa hpb 1 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560662 (p : ℝ) (hpa : (263/80 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (408340481/341900000 : ℝ) (382364577/170950000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p66 p hpa hpb 2 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560670 (p : ℝ) (hpa : (263/80 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (408340481/341900000 : ℝ) (382364577/170950000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p67 p hpa hpb 0 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560671 (p : ℝ) (hpa : (263/80 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (408340481/341900000 : ℝ) (382364577/170950000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p67 p hpa hpb 1 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560672 (p : ℝ) (hpa : (263/80 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (408340481/341900000 : ℝ) (382364577/170950000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p67 p hpa hpb 2 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560680 (p : ℝ) (hpa : (263/80 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (408340481/341900000 : ℝ) (382364577/170950000 : ℝ) (71317/100000 : ℝ)
      X ![![0,2,1],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p68 p hpa hpb 0 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560681 (p : ℝ) (hpa : (263/80 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (408340481/341900000 : ℝ) (382364577/170950000 : ℝ) (71317/100000 : ℝ)
      X ![![0,2,1],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p68 p hpa hpb 1 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560690 (p : ℝ) (hpa : (421/128 : ℝ)≤p) (hpb : p≤(1053/320 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (653955827/547300000 : ℝ) (611747859/273650000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p69 p hpa hpb 0 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560691 (p : ℝ) (hpa : (421/128 : ℝ)≤p) (hpb : p≤(1053/320 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (653955827/547300000 : ℝ) (611747859/273650000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p69 p hpa hpb 1 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560692 (p : ℝ) (hpa : (421/128 : ℝ)≤p) (hpb : p≤(1053/320 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (653955827/547300000 : ℝ) (611747859/273650000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p69 p hpa hpb 2 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560693 (p : ℝ) (hpa : (421/128 : ℝ)≤p) (hpb : p≤(1053/320 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (653955827/547300000 : ℝ) (611747859/273650000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p69 p hpa hpb 3 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560700 (p : ℝ) (hpa : (1053/320 : ℝ)≤p) (hpb : p≤(2107/640 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125878247/105300000 : ℝ) (39212333/17550000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p70 p hpa hpb 0 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560701 (p : ℝ) (hpa : (1053/320 : ℝ)≤p) (hpb : p≤(2107/640 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125878247/105300000 : ℝ) (39212333/17550000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p70 p hpa hpb 1 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560702 (p : ℝ) (hpa : (1053/320 : ℝ)≤p) (hpb : p≤(2107/640 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125878247/105300000 : ℝ) (39212333/17550000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p70 p hpa hpb 2 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560703 (p : ℝ) (hpa : (1053/320 : ℝ)≤p) (hpb : p≤(2107/640 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125878247/105300000 : ℝ) (39212333/17550000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p70 p hpa hpb 3 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560710 (p : ℝ) (hpa : (2107/640 : ℝ)≤p) (hpb : p≤(527/160 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (3275889709/2739100000 : ℝ) (3058384653/1369550000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p71 p hpa hpb 0 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560711 (p : ℝ) (hpa : (2107/640 : ℝ)≤p) (hpb : p≤(527/160 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (3275889709/2739100000 : ℝ) (3058384653/1369550000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p71 p hpa hpb 1 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560712 (p : ℝ) (hpa : (2107/640 : ℝ)≤p) (hpb : p≤(527/160 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (3275889709/2739100000 : ℝ) (3058384653/1369550000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p71 p hpa hpb 2 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560713 (p : ℝ) (hpa : (2107/640 : ℝ)≤p) (hpb : p≤(527/160 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (3275889709/2739100000 : ℝ) (3058384653/1369550000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p71 p hpa hpb 3 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560720 (p : ℝ) (hpa : (527/160 : ℝ)≤p) (hpb : p≤(2109/640 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (819736249/685100000 : ℝ) (764551833/342550000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p72 p hpa hpb 0 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560721 (p : ℝ) (hpa : (527/160 : ℝ)≤p) (hpb : p≤(2109/640 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (819736249/685100000 : ℝ) (764551833/342550000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p72 p hpa hpb 1 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560722 (p : ℝ) (hpa : (527/160 : ℝ)≤p) (hpb : p≤(2109/640 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (819736249/685100000 : ℝ) (764551833/342550000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p72 p hpa hpb 2 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560723 (p : ℝ) (hpa : (527/160 : ℝ)≤p) (hpb : p≤(2109/640 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (819736249/685100000 : ℝ) (764551833/342550000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p72 p hpa hpb 3 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560730 (p : ℝ) (hpa : (527/160 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (819736249/685100000 : ℝ) (764551833/342550000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p73 p hpa hpb 0 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560731 (p : ℝ) (hpa : (527/160 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (819736249/685100000 : ℝ) (764551833/342550000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p73 p hpa hpb 1 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560740 (p : ℝ) (hpa : (527/160 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (819736249/685100000 : ℝ) (764551833/342550000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p74 p hpa hpb 0 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560741 (p : ℝ) (hpa : (527/160 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (819736249/685100000 : ℝ) (764551833/342550000 : ℝ) (71317/100000 : ℝ)
      X ![![0,2,1],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p74 p hpa hpb 1 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560742 (p : ℝ) (hpa : (527/160 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (819736249/685100000 : ℝ) (764551833/342550000 : ℝ) (71317/100000 : ℝ)
      X ![![0,2,1],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p74 p hpa hpb 2 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560750 (p : ℝ) (hpa : (527/160 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (819736249/685100000 : ℝ) (764551833/342550000 : ℝ) (71317/100000 : ℝ)
      X ![![0,2,1],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r122 p hpa hpb 0 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560760 (p : ℝ) (hpa : (527/160 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (819736249/685100000 : ℝ) (764551833/342550000 : ℝ) (71317/100000 : ℝ)
      X ![![0,2,1],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r123 p hpa hpb 0 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560770 (p : ℝ) (hpa : (2109/640 : ℝ)≤p) (hpb : p≤(211/64 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (172736857/144300000 : ℝ) (1019343337/456950000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p77 p hpa hpb 0 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560771 (p : ℝ) (hpa : (2109/640 : ℝ)≤p) (hpb : p≤(211/64 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (172736857/144300000 : ℝ) (1019343337/456950000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p77 p hpa hpb 1 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560772 (p : ℝ) (hpa : (2109/640 : ℝ)≤p) (hpb : p≤(211/64 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (172736857/144300000 : ℝ) (1019343337/456950000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p77 p hpa hpb 2 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560773 (p : ℝ) (hpa : (2109/640 : ℝ)≤p) (hpb : p≤(211/64 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (172736857/144300000 : ℝ) (1019343337/456950000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p77 p hpa hpb 3 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560780 (p : ℝ) (hpa : (211/64 : ℝ)≤p) (hpb : p≤(2111/640 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (328505557/274300000 : ℝ) (305785269/137150000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p78 p hpa hpb 0 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560781 (p : ℝ) (hpa : (211/64 : ℝ)≤p) (hpb : p≤(2111/640 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (328505557/274300000 : ℝ) (305785269/137150000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p78 p hpa hpb 1 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560782 (p : ℝ) (hpa : (211/64 : ℝ)≤p) (hpb : p≤(2111/640 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (328505557/274300000 : ℝ) (305785269/137150000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p78 p hpa hpb 2 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560783 (p : ℝ) (hpa : (211/64 : ℝ)≤p) (hpb : p≤(2111/640 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (328505557/274300000 : ℝ) (305785269/137150000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p78 p hpa hpb 3 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560790 (p : ℝ) (hpa : (2111/640 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (3288110857/2744300000 : ℝ) (3057675369/1372150000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p79 p hpa hpb 0 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560791 (p : ℝ) (hpa : (2111/640 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (3288110857/2744300000 : ℝ) (3057675369/1372150000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p79 p hpa hpb 1 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560792 (p : ℝ) (hpa : (2111/640 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (3288110857/2744300000 : ℝ) (3057675369/1372150000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p79 p hpa hpb 2 X hFrame hEscape hTails

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560793 (p : ℝ) (hpa : (2111/640 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (3288110857/2744300000 : ℝ) (3057675369/1372150000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  exact Hlawka320.b1r56p79 p hpa hpb 3 X hFrame hEscape hTails

end HlawkaSchatten.DiagonalCutoff4

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 10000000

namespace HlawkaSchatten.MiddlePrimal

private theorem cert0 (p : ℝ) (hlo : (13/4 : ℝ)≤p) (hhi : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (affineFrameK (13/4 : ℝ) (118099/100000 : ℝ) (19/5 : ℝ) p) (affineFrameA (13/4 : ℝ) (37761/50000 : ℝ) (11/4 : ℝ) p) (71317/100000 : ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true))
    (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  by_cases cut0 : p≤(131/40 : ℝ)
  · by_cases cut1 : p≤(261/80 : ℝ)
    · by_cases cut2 : p≤(521/160 : ℝ)
      · by_cases cut3 : p≤(1041/320 : ℝ)
        · by_cases cut4 : p≤(2081/640 : ℝ)
          · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
              (show (13/4 : ℝ)≤(13/4 : ℝ) by norm_num) hlo (by norm_num) (by norm_num) hFrame
            exact middlePrimal_replay_relativeHlawka320Band1BoxCap560000 p hlo cut4 X (by
              convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
          · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
              (show (13/4 : ℝ)≤(2081/640 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut4)) (by norm_num) (by norm_num) hFrame
            exact middlePrimal_replay_relativeHlawka320Band1BoxCap560100 p (le_of_lt (lt_of_not_ge cut4)) cut3 X (by
              convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
        · by_cases cut4 : p≤(2083/640 : ℝ)
          · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
              (show (13/4 : ℝ)≤(1041/320 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut3)) (by norm_num) (by norm_num) hFrame
            exact middlePrimal_replay_relativeHlawka320Band1BoxCap560120 p (le_of_lt (lt_of_not_ge cut3)) cut4 X (by
              convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
          · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
              (show (13/4 : ℝ)≤(2083/640 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut4)) (by norm_num) (by norm_num) hFrame
            exact middlePrimal_replay_relativeHlawka320Band1BoxCap560140 p (le_of_lt (lt_of_not_ge cut4)) cut2 X (by
              convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
      · by_cases cut3 : p≤(1043/320 : ℝ)
        · by_cases cut4 : p≤(417/128 : ℝ)
          · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
              (show (13/4 : ℝ)≤(521/160 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut2)) (by norm_num) (by norm_num) hFrame
            exact middlePrimal_replay_relativeHlawka320Band1BoxCap560160 p (le_of_lt (lt_of_not_ge cut2)) cut4 X (by
              convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
          · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
              (show (13/4 : ℝ)≤(417/128 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut4)) (by norm_num) (by norm_num) hFrame
            exact middlePrimal_replay_relativeHlawka320Band1BoxCap560210 p (le_of_lt (lt_of_not_ge cut4)) cut3 X (by
              convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
        · by_cases cut4 : p≤(2087/640 : ℝ)
          · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
              (show (13/4 : ℝ)≤(1043/320 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut3)) (by norm_num) (by norm_num) hFrame
            exact middlePrimal_replay_relativeHlawka320Band1BoxCap560220 p (le_of_lt (lt_of_not_ge cut3)) cut4 X (by
              convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
          · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
              (show (13/4 : ℝ)≤(2087/640 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut4)) (by norm_num) (by norm_num) hFrame
            exact middlePrimal_replay_relativeHlawka320Band1BoxCap560240 p (le_of_lt (lt_of_not_ge cut4)) cut1 X (by
              convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
    · by_cases cut2 : p≤(523/160 : ℝ)
      · by_cases cut3 : p≤(209/64 : ℝ)
        · by_cases cut4 : p≤(2089/640 : ℝ)
          · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
              (show (13/4 : ℝ)≤(261/80 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut1)) (by norm_num) (by norm_num) hFrame
            exact middlePrimal_replay_relativeHlawka320Band1BoxCap560250 p (le_of_lt (lt_of_not_ge cut1)) cut4 X (by
              convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
          · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
              (show (13/4 : ℝ)≤(2089/640 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut4)) (by norm_num) (by norm_num) hFrame
            exact middlePrimal_replay_relativeHlawka320Band1BoxCap560320 p (le_of_lt (lt_of_not_ge cut4)) cut3 X (by
              convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
        · by_cases cut4 : p≤(2091/640 : ℝ)
          · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
              (show (13/4 : ℝ)≤(209/64 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut3)) (by norm_num) (by norm_num) hFrame
            exact middlePrimal_replay_relativeHlawka320Band1BoxCap560330 p (le_of_lt (lt_of_not_ge cut3)) cut4 X (by
              convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
          · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
              (show (13/4 : ℝ)≤(2091/640 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut4)) (by norm_num) (by norm_num) hFrame
            exact middlePrimal_replay_relativeHlawka320Band1BoxCap560340 p (le_of_lt (lt_of_not_ge cut4)) cut2 X (by
              convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
      · by_cases cut3 : p≤(1047/320 : ℝ)
        · by_cases cut4 : p≤(2093/640 : ℝ)
          · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
              (show (13/4 : ℝ)≤(523/160 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut2)) (by norm_num) (by norm_num) hFrame
            exact middlePrimal_replay_relativeHlawka320Band1BoxCap560350 p (le_of_lt (lt_of_not_ge cut2)) cut4 X (by
              convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
          · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
              (show (13/4 : ℝ)≤(2093/640 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut4)) (by norm_num) (by norm_num) hFrame
            exact middlePrimal_replay_relativeHlawka320Band1BoxCap560390 p (le_of_lt (lt_of_not_ge cut4)) cut3 X (by
              convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
        · by_cases cut4 : p≤(419/128 : ℝ)
          · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
              (show (13/4 : ℝ)≤(1047/320 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut3)) (by norm_num) (by norm_num) hFrame
            exact middlePrimal_replay_relativeHlawka320Band1BoxCap560400 p (le_of_lt (lt_of_not_ge cut3)) cut4 X (by
              convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
          · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
              (show (13/4 : ℝ)≤(419/128 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut4)) (by norm_num) (by norm_num) hFrame
            exact middlePrimal_replay_relativeHlawka320Band1BoxCap560410 p (le_of_lt (lt_of_not_ge cut4)) cut0 X (by
              convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
  · by_cases cut1 : p≤(263/80 : ℝ)
    · by_cases cut2 : p≤(105/32 : ℝ)
      · by_cases cut3 : p≤(1049/320 : ℝ)
        · by_cases cut4 : p≤(2097/640 : ℝ)
          · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
              (show (13/4 : ℝ)≤(131/40 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut0)) (by norm_num) (by norm_num) hFrame
            exact middlePrimal_replay_relativeHlawka320Band1BoxCap560420 p (le_of_lt (lt_of_not_ge cut0)) cut4 X (by
              convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
          · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
              (show (13/4 : ℝ)≤(2097/640 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut4)) (by norm_num) (by norm_num) hFrame
            exact middlePrimal_replay_relativeHlawka320Band1BoxCap560520 p (le_of_lt (lt_of_not_ge cut4)) cut3 X (by
              convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
        · by_cases cut4 : p≤(2099/640 : ℝ)
          · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
              (show (13/4 : ℝ)≤(1049/320 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut3)) (by norm_num) (by norm_num) hFrame
            exact middlePrimal_replay_relativeHlawka320Band1BoxCap560530 p (le_of_lt (lt_of_not_ge cut3)) cut4 X (by
              convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
          · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
              (show (13/4 : ℝ)≤(2099/640 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut4)) (by norm_num) (by norm_num) hFrame
            exact middlePrimal_replay_relativeHlawka320Band1BoxCap560540 p (le_of_lt (lt_of_not_ge cut4)) cut2 X (by
              convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
      · by_cases cut3 : p≤(1051/320 : ℝ)
        · by_cases cut4 : p≤(2101/640 : ℝ)
          · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
              (show (13/4 : ℝ)≤(105/32 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut2)) (by norm_num) (by norm_num) hFrame
            exact middlePrimal_replay_relativeHlawka320Band1BoxCap560550 p (le_of_lt (lt_of_not_ge cut2)) cut4 X (by
              convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
          · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
              (show (13/4 : ℝ)≤(2101/640 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut4)) (by norm_num) (by norm_num) hFrame
            exact middlePrimal_replay_relativeHlawka320Band1BoxCap560590 p (le_of_lt (lt_of_not_ge cut4)) cut3 X (by
              convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
        · by_cases cut4 : p≤(2103/640 : ℝ)
          · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
              (show (13/4 : ℝ)≤(1051/320 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut3)) (by norm_num) (by norm_num) hFrame
            exact middlePrimal_replay_relativeHlawka320Band1BoxCap560600 p (le_of_lt (lt_of_not_ge cut3)) cut4 X (by
              convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
          · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
              (show (13/4 : ℝ)≤(2103/640 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut4)) (by norm_num) (by norm_num) hFrame
            exact middlePrimal_replay_relativeHlawka320Band1BoxCap560610 p (le_of_lt (lt_of_not_ge cut4)) cut1 X (by
              convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
    · by_cases cut2 : p≤(527/160 : ℝ)
      · by_cases cut3 : p≤(1053/320 : ℝ)
        · by_cases cut4 : p≤(421/128 : ℝ)
          · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
              (show (13/4 : ℝ)≤(263/80 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut1)) (by norm_num) (by norm_num) hFrame
            exact middlePrimal_replay_relativeHlawka320Band1BoxCap560620 p (le_of_lt (lt_of_not_ge cut1)) cut4 X (by
              convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
          · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
              (show (13/4 : ℝ)≤(421/128 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut4)) (by norm_num) (by norm_num) hFrame
            exact middlePrimal_replay_relativeHlawka320Band1BoxCap560690 p (le_of_lt (lt_of_not_ge cut4)) cut3 X (by
              convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
        · by_cases cut4 : p≤(2107/640 : ℝ)
          · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
              (show (13/4 : ℝ)≤(1053/320 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut3)) (by norm_num) (by norm_num) hFrame
            exact middlePrimal_replay_relativeHlawka320Band1BoxCap560700 p (le_of_lt (lt_of_not_ge cut3)) cut4 X (by
              convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
          · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
              (show (13/4 : ℝ)≤(2107/640 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut4)) (by norm_num) (by norm_num) hFrame
            exact middlePrimal_replay_relativeHlawka320Band1BoxCap560710 p (le_of_lt (lt_of_not_ge cut4)) cut2 X (by
              convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
      · by_cases cut3 : p≤(211/64 : ℝ)
        · by_cases cut4 : p≤(2109/640 : ℝ)
          · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
              (show (13/4 : ℝ)≤(527/160 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut2)) (by norm_num) (by norm_num) hFrame
            exact middlePrimal_replay_relativeHlawka320Band1BoxCap560720 p (le_of_lt (lt_of_not_ge cut2)) cut4 X (by
              convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
          · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
              (show (13/4 : ℝ)≤(2109/640 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut4)) (by norm_num) (by norm_num) hFrame
            exact middlePrimal_replay_relativeHlawka320Band1BoxCap560770 p (le_of_lt (lt_of_not_ge cut4)) cut3 X (by
              convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
        · by_cases cut4 : p≤(2111/640 : ℝ)
          · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
              (show (13/4 : ℝ)≤(211/64 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut3)) (by norm_num) (by norm_num) hFrame
            exact middlePrimal_replay_relativeHlawka320Band1BoxCap560780 p (le_of_lt (lt_of_not_ge cut3)) cut4 X (by
              convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
          · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
              (show (13/4 : ℝ)≤(2111/640 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut4)) (by norm_num) (by norm_num) hFrame
            exact middlePrimal_replay_relativeHlawka320Band1BoxCap560790 p (le_of_lt (lt_of_not_ge cut4)) hhi X (by
              convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails

private theorem cert1 (p : ℝ) (hlo : (13/4 : ℝ)≤p) (hhi : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (affineFrameK (13/4 : ℝ) (118099/100000 : ℝ) (19/5 : ℝ) p) (affineFrameA (13/4 : ℝ) (37761/50000 : ℝ) (11/4 : ℝ) p) (71317/100000 : ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true))
    (hEscape : (-41/50 : ℝ)*X 0 0 + (-7/80 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  by_cases cut0 : p≤(131/40 : ℝ)
  · by_cases cut1 : p≤(261/80 : ℝ)
    · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
        (show (13/4 : ℝ)≤(13/4 : ℝ) by norm_num) hlo (by norm_num) (by norm_num) hFrame
      exact middlePrimal_replay_relativeHlawka320Band1BoxCap560040 p hlo cut1 X (by
        convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
    · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
        (show (13/4 : ℝ)≤(261/80 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut1)) (by norm_num) (by norm_num) hFrame
      exact middlePrimal_replay_relativeHlawka320Band1BoxCap560290 p (le_of_lt (lt_of_not_ge cut1)) cut0 X (by
        convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
  · by_cases cut1 : p≤(263/80 : ℝ)
    · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
        (show (13/4 : ℝ)≤(131/40 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut0)) (by norm_num) (by norm_num) hFrame
      exact middlePrimal_replay_relativeHlawka320Band1BoxCap560460 p (le_of_lt (lt_of_not_ge cut0)) cut1 X (by
        convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
    · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
        (show (13/4 : ℝ)≤(263/80 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut1)) (by norm_num) (by norm_num) hFrame
      exact middlePrimal_replay_relativeHlawka320Band1BoxCap560660 p (le_of_lt (lt_of_not_ge cut1)) hhi X (by
        convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails

private theorem cert2 (p : ℝ) (hlo : (13/4 : ℝ)≤p) (hhi : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (affineFrameK (13/4 : ℝ) (118099/100000 : ℝ) (19/5 : ℝ) p) (affineFrameA (13/4 : ℝ) (37761/50000 : ℝ) (11/4 : ℝ) p) (71317/100000 : ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true))
    (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  by_cases cut0 : p≤(131/40 : ℝ)
  · by_cases cut1 : p≤(261/80 : ℝ)
    · by_cases cut2 : p≤(521/160 : ℝ)
      · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
          (show (13/4 : ℝ)≤(13/4 : ℝ) by norm_num) hlo (by norm_num) (by norm_num) hFrame
        exact middlePrimal_replay_relativeHlawka320Band1BoxCap560010 p hlo cut2 X (by
          convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
      · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
          (show (13/4 : ℝ)≤(521/160 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut2)) (by norm_num) (by norm_num) hFrame
        exact middlePrimal_replay_relativeHlawka320Band1BoxCap560180 p (le_of_lt (lt_of_not_ge cut2)) cut1 X (by
          convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
    · by_cases cut2 : p≤(523/160 : ℝ)
      · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
          (show (13/4 : ℝ)≤(261/80 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut1)) (by norm_num) (by norm_num) hFrame
        exact middlePrimal_replay_relativeHlawka320Band1BoxCap560260 p (le_of_lt (lt_of_not_ge cut1)) cut2 X (by
          convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
      · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
          (show (13/4 : ℝ)≤(523/160 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut2)) (by norm_num) (by norm_num) hFrame
        exact middlePrimal_replay_relativeHlawka320Band1BoxCap560360 p (le_of_lt (lt_of_not_ge cut2)) cut0 X (by
          convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
  · by_cases cut1 : p≤(263/80 : ℝ)
    · by_cases cut2 : p≤(105/32 : ℝ)
      · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
          (show (13/4 : ℝ)≤(131/40 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut0)) (by norm_num) (by norm_num) hFrame
        exact middlePrimal_replay_relativeHlawka320Band1BoxCap560430 p (le_of_lt (lt_of_not_ge cut0)) cut2 X (by
          convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
      · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
          (show (13/4 : ℝ)≤(105/32 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut2)) (by norm_num) (by norm_num) hFrame
        exact middlePrimal_replay_relativeHlawka320Band1BoxCap560560 p (le_of_lt (lt_of_not_ge cut2)) cut1 X (by
          convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
    · by_cases cut2 : p≤(527/160 : ℝ)
      · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
          (show (13/4 : ℝ)≤(263/80 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut1)) (by norm_num) (by norm_num) hFrame
        exact middlePrimal_replay_relativeHlawka320Band1BoxCap560630 p (le_of_lt (lt_of_not_ge cut1)) cut2 X (by
          convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
      · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
          (show (13/4 : ℝ)≤(527/160 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut2)) (by norm_num) (by norm_num) hFrame
        exact middlePrimal_replay_relativeHlawka320Band1BoxCap560730 p (le_of_lt (lt_of_not_ge cut2)) hhi X (by
          convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails

private theorem cert3 (p : ℝ) (hlo : (13/4 : ℝ)≤p) (hhi : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (affineFrameK (13/4 : ℝ) (118099/100000 : ℝ) (19/5 : ℝ) p) (affineFrameA (13/4 : ℝ) (37761/50000 : ℝ) (11/4 : ℝ) p) (71317/100000 : ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true))
    (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  by_cases cut0 : p≤(131/40 : ℝ)
  · by_cases cut1 : p≤(261/80 : ℝ)
    · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
        (show (13/4 : ℝ)≤(13/4 : ℝ) by norm_num) hlo (by norm_num) (by norm_num) hFrame
      exact middlePrimal_replay_relativeHlawka320Band1BoxCap560041 p hlo cut1 X (by
        convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
    · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
        (show (13/4 : ℝ)≤(261/80 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut1)) (by norm_num) (by norm_num) hFrame
      exact middlePrimal_replay_relativeHlawka320Band1BoxCap560291 p (le_of_lt (lt_of_not_ge cut1)) cut0 X (by
        convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
  · by_cases cut1 : p≤(263/80 : ℝ)
    · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
        (show (13/4 : ℝ)≤(131/40 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut0)) (by norm_num) (by norm_num) hFrame
      exact middlePrimal_replay_relativeHlawka320Band1BoxCap560461 p (le_of_lt (lt_of_not_ge cut0)) cut1 X (by
        convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
    · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
        (show (13/4 : ℝ)≤(263/80 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut1)) (by norm_num) (by norm_num) hFrame
      exact middlePrimal_replay_relativeHlawka320Band1BoxCap560661 p (le_of_lt (lt_of_not_ge cut1)) hhi X (by
        convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails

private theorem cert4 (p : ℝ) (hlo : (13/4 : ℝ)≤p) (hhi : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (affineFrameK (13/4 : ℝ) (118099/100000 : ℝ) (19/5 : ℝ) p) (affineFrameA (13/4 : ℝ) (37761/50000 : ℝ) (11/4 : ℝ) p) (71317/100000 : ℝ) X ![![0,1,2],![1,0,2],![2,1,0]] (fun _ _ => true))
    (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  by_cases cut0 : p≤(131/40 : ℝ)
  · by_cases cut1 : p≤(261/80 : ℝ)
    · by_cases cut2 : p≤(521/160 : ℝ)
      · by_cases cut3 : p≤(1041/320 : ℝ)
        · by_cases cut4 : p≤(2081/640 : ℝ)
          · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
              (show (13/4 : ℝ)≤(13/4 : ℝ) by norm_num) hlo (by norm_num) (by norm_num) hFrame
            exact middlePrimal_replay_relativeHlawka320Band1BoxCap560001 p hlo cut4 X (by
              convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
          · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
              (show (13/4 : ℝ)≤(2081/640 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut4)) (by norm_num) (by norm_num) hFrame
            exact middlePrimal_replay_relativeHlawka320Band1BoxCap560101 p (le_of_lt (lt_of_not_ge cut4)) cut3 X (by
              convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
        · by_cases cut4 : p≤(2083/640 : ℝ)
          · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
              (show (13/4 : ℝ)≤(1041/320 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut3)) (by norm_num) (by norm_num) hFrame
            exact middlePrimal_replay_relativeHlawka320Band1BoxCap560121 p (le_of_lt (lt_of_not_ge cut3)) cut4 X (by
              convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
          · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
              (show (13/4 : ℝ)≤(2083/640 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut4)) (by norm_num) (by norm_num) hFrame
            exact middlePrimal_replay_relativeHlawka320Band1BoxCap560141 p (le_of_lt (lt_of_not_ge cut4)) cut2 X (by
              convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
      · by_cases cut3 : p≤(1043/320 : ℝ)
        · by_cases cut4 : p≤(417/128 : ℝ)
          · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
              (show (13/4 : ℝ)≤(521/160 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut2)) (by norm_num) (by norm_num) hFrame
            exact middlePrimal_replay_relativeHlawka320Band1BoxCap560161 p (le_of_lt (lt_of_not_ge cut2)) cut4 X (by
              convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
          · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
              (show (13/4 : ℝ)≤(417/128 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut4)) (by norm_num) (by norm_num) hFrame
            exact middlePrimal_replay_relativeHlawka320Band1BoxCap560211 p (le_of_lt (lt_of_not_ge cut4)) cut3 X (by
              convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
        · by_cases cut4 : p≤(2087/640 : ℝ)
          · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
              (show (13/4 : ℝ)≤(1043/320 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut3)) (by norm_num) (by norm_num) hFrame
            exact middlePrimal_replay_relativeHlawka320Band1BoxCap560221 p (le_of_lt (lt_of_not_ge cut3)) cut4 X (by
              convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
          · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
              (show (13/4 : ℝ)≤(2087/640 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut4)) (by norm_num) (by norm_num) hFrame
            exact middlePrimal_replay_relativeHlawka320Band1BoxCap560241 p (le_of_lt (lt_of_not_ge cut4)) cut1 X (by
              convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
    · by_cases cut2 : p≤(523/160 : ℝ)
      · by_cases cut3 : p≤(209/64 : ℝ)
        · by_cases cut4 : p≤(2089/640 : ℝ)
          · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
              (show (13/4 : ℝ)≤(261/80 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut1)) (by norm_num) (by norm_num) hFrame
            exact middlePrimal_replay_relativeHlawka320Band1BoxCap560251 p (le_of_lt (lt_of_not_ge cut1)) cut4 X (by
              convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
          · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
              (show (13/4 : ℝ)≤(2089/640 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut4)) (by norm_num) (by norm_num) hFrame
            exact middlePrimal_replay_relativeHlawka320Band1BoxCap560321 p (le_of_lt (lt_of_not_ge cut4)) cut3 X (by
              convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
        · by_cases cut4 : p≤(2091/640 : ℝ)
          · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
              (show (13/4 : ℝ)≤(209/64 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut3)) (by norm_num) (by norm_num) hFrame
            exact middlePrimal_replay_relativeHlawka320Band1BoxCap560331 p (le_of_lt (lt_of_not_ge cut3)) cut4 X (by
              convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
          · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
              (show (13/4 : ℝ)≤(2091/640 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut4)) (by norm_num) (by norm_num) hFrame
            exact middlePrimal_replay_relativeHlawka320Band1BoxCap560341 p (le_of_lt (lt_of_not_ge cut4)) cut2 X (by
              convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
      · by_cases cut3 : p≤(1047/320 : ℝ)
        · by_cases cut4 : p≤(2093/640 : ℝ)
          · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
              (show (13/4 : ℝ)≤(523/160 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut2)) (by norm_num) (by norm_num) hFrame
            exact middlePrimal_replay_relativeHlawka320Band1BoxCap560351 p (le_of_lt (lt_of_not_ge cut2)) cut4 X (by
              convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
          · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
              (show (13/4 : ℝ)≤(2093/640 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut4)) (by norm_num) (by norm_num) hFrame
            exact middlePrimal_replay_relativeHlawka320Band1BoxCap560391 p (le_of_lt (lt_of_not_ge cut4)) cut3 X (by
              convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
        · by_cases cut4 : p≤(419/128 : ℝ)
          · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
              (show (13/4 : ℝ)≤(1047/320 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut3)) (by norm_num) (by norm_num) hFrame
            exact middlePrimal_replay_relativeHlawka320Band1BoxCap560401 p (le_of_lt (lt_of_not_ge cut3)) cut4 X (by
              convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
          · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
              (show (13/4 : ℝ)≤(419/128 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut4)) (by norm_num) (by norm_num) hFrame
            exact middlePrimal_replay_relativeHlawka320Band1BoxCap560411 p (le_of_lt (lt_of_not_ge cut4)) cut0 X (by
              convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
  · by_cases cut1 : p≤(263/80 : ℝ)
    · by_cases cut2 : p≤(105/32 : ℝ)
      · by_cases cut3 : p≤(1049/320 : ℝ)
        · by_cases cut4 : p≤(2097/640 : ℝ)
          · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
              (show (13/4 : ℝ)≤(131/40 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut0)) (by norm_num) (by norm_num) hFrame
            exact middlePrimal_replay_relativeHlawka320Band1BoxCap560421 p (le_of_lt (lt_of_not_ge cut0)) cut4 X (by
              convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
          · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
              (show (13/4 : ℝ)≤(2097/640 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut4)) (by norm_num) (by norm_num) hFrame
            exact middlePrimal_replay_relativeHlawka320Band1BoxCap560521 p (le_of_lt (lt_of_not_ge cut4)) cut3 X (by
              convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
        · by_cases cut4 : p≤(2099/640 : ℝ)
          · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
              (show (13/4 : ℝ)≤(1049/320 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut3)) (by norm_num) (by norm_num) hFrame
            exact middlePrimal_replay_relativeHlawka320Band1BoxCap560531 p (le_of_lt (lt_of_not_ge cut3)) cut4 X (by
              convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
          · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
              (show (13/4 : ℝ)≤(2099/640 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut4)) (by norm_num) (by norm_num) hFrame
            exact middlePrimal_replay_relativeHlawka320Band1BoxCap560541 p (le_of_lt (lt_of_not_ge cut4)) cut2 X (by
              convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
      · by_cases cut3 : p≤(1051/320 : ℝ)
        · by_cases cut4 : p≤(2101/640 : ℝ)
          · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
              (show (13/4 : ℝ)≤(105/32 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut2)) (by norm_num) (by norm_num) hFrame
            exact middlePrimal_replay_relativeHlawka320Band1BoxCap560551 p (le_of_lt (lt_of_not_ge cut2)) cut4 X (by
              convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
          · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
              (show (13/4 : ℝ)≤(2101/640 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut4)) (by norm_num) (by norm_num) hFrame
            exact middlePrimal_replay_relativeHlawka320Band1BoxCap560591 p (le_of_lt (lt_of_not_ge cut4)) cut3 X (by
              convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
        · by_cases cut4 : p≤(2103/640 : ℝ)
          · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
              (show (13/4 : ℝ)≤(1051/320 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut3)) (by norm_num) (by norm_num) hFrame
            exact middlePrimal_replay_relativeHlawka320Band1BoxCap560601 p (le_of_lt (lt_of_not_ge cut3)) cut4 X (by
              convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
          · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
              (show (13/4 : ℝ)≤(2103/640 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut4)) (by norm_num) (by norm_num) hFrame
            exact middlePrimal_replay_relativeHlawka320Band1BoxCap560611 p (le_of_lt (lt_of_not_ge cut4)) cut1 X (by
              convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
    · by_cases cut2 : p≤(527/160 : ℝ)
      · by_cases cut3 : p≤(1053/320 : ℝ)
        · by_cases cut4 : p≤(421/128 : ℝ)
          · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
              (show (13/4 : ℝ)≤(263/80 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut1)) (by norm_num) (by norm_num) hFrame
            exact middlePrimal_replay_relativeHlawka320Band1BoxCap560621 p (le_of_lt (lt_of_not_ge cut1)) cut4 X (by
              convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
          · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
              (show (13/4 : ℝ)≤(421/128 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut4)) (by norm_num) (by norm_num) hFrame
            exact middlePrimal_replay_relativeHlawka320Band1BoxCap560691 p (le_of_lt (lt_of_not_ge cut4)) cut3 X (by
              convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
        · by_cases cut4 : p≤(2107/640 : ℝ)
          · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
              (show (13/4 : ℝ)≤(1053/320 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut3)) (by norm_num) (by norm_num) hFrame
            exact middlePrimal_replay_relativeHlawka320Band1BoxCap560701 p (le_of_lt (lt_of_not_ge cut3)) cut4 X (by
              convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
          · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
              (show (13/4 : ℝ)≤(2107/640 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut4)) (by norm_num) (by norm_num) hFrame
            exact middlePrimal_replay_relativeHlawka320Band1BoxCap560711 p (le_of_lt (lt_of_not_ge cut4)) cut2 X (by
              convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
      · by_cases cut3 : p≤(211/64 : ℝ)
        · by_cases cut4 : p≤(2109/640 : ℝ)
          · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
              (show (13/4 : ℝ)≤(527/160 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut2)) (by norm_num) (by norm_num) hFrame
            exact middlePrimal_replay_relativeHlawka320Band1BoxCap560721 p (le_of_lt (lt_of_not_ge cut2)) cut4 X (by
              convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
          · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
              (show (13/4 : ℝ)≤(2109/640 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut4)) (by norm_num) (by norm_num) hFrame
            exact middlePrimal_replay_relativeHlawka320Band1BoxCap560771 p (le_of_lt (lt_of_not_ge cut4)) cut3 X (by
              convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
        · by_cases cut4 : p≤(2111/640 : ℝ)
          · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
              (show (13/4 : ℝ)≤(211/64 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut3)) (by norm_num) (by norm_num) hFrame
            exact middlePrimal_replay_relativeHlawka320Band1BoxCap560781 p (le_of_lt (lt_of_not_ge cut3)) cut4 X (by
              convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
          · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
              (show (13/4 : ℝ)≤(2111/640 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut4)) (by norm_num) (by norm_num) hFrame
            exact middlePrimal_replay_relativeHlawka320Band1BoxCap560791 p (le_of_lt (lt_of_not_ge cut4)) hhi X (by
              convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails

private theorem cert5 (p : ℝ) (hlo : (13/4 : ℝ)≤p) (hhi : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (affineFrameK (13/4 : ℝ) (118099/100000 : ℝ) (19/5 : ℝ) p) (affineFrameA (13/4 : ℝ) (37761/50000 : ℝ) (11/4 : ℝ) p) (71317/100000 : ℝ) X ![![0,1,2],![1,0,2],![2,1,0]] (fun _ _ => true))
    (hEscape : (-41/50 : ℝ)*X 0 0 + (-7/80 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  by_cases cut0 : p≤(131/40 : ℝ)
  · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
      (show (13/4 : ℝ)≤(13/4 : ℝ) by norm_num) hlo (by norm_num) (by norm_num) hFrame
    exact middlePrimal_replay_relativeHlawka320Band1BoxCap560070 p hlo cut0 X (by
      convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
  · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
      (show (13/4 : ℝ)≤(131/40 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut0)) (by norm_num) (by norm_num) hFrame
    exact middlePrimal_replay_relativeHlawka320Band1BoxCap560490 p (le_of_lt (lt_of_not_ge cut0)) hhi X (by
      convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails

private theorem cert6 (p : ℝ) (hlo : (13/4 : ℝ)≤p) (hhi : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (affineFrameK (13/4 : ℝ) (118099/100000 : ℝ) (19/5 : ℝ) p) (affineFrameA (13/4 : ℝ) (37761/50000 : ℝ) (11/4 : ℝ) p) (71317/100000 : ℝ) X ![![0,1,2],![1,0,2],![2,1,0]] (fun _ _ => true))
    (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  by_cases cut0 : p≤(131/40 : ℝ)
  · by_cases cut1 : p≤(261/80 : ℝ)
    · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
        (show (13/4 : ℝ)≤(13/4 : ℝ) by norm_num) hlo (by norm_num) (by norm_num) hFrame
      exact middlePrimal_replay_relativeHlawka320Band1BoxCap560042 p hlo cut1 X (by
        convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
    · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
        (show (13/4 : ℝ)≤(261/80 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut1)) (by norm_num) (by norm_num) hFrame
      exact middlePrimal_replay_relativeHlawka320Band1BoxCap560292 p (le_of_lt (lt_of_not_ge cut1)) cut0 X (by
        convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
  · by_cases cut1 : p≤(263/80 : ℝ)
    · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
        (show (13/4 : ℝ)≤(131/40 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut0)) (by norm_num) (by norm_num) hFrame
      exact middlePrimal_replay_relativeHlawka320Band1BoxCap560462 p (le_of_lt (lt_of_not_ge cut0)) cut1 X (by
        convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
    · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
        (show (13/4 : ℝ)≤(263/80 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut1)) (by norm_num) (by norm_num) hFrame
      exact middlePrimal_replay_relativeHlawka320Band1BoxCap560662 p (le_of_lt (lt_of_not_ge cut1)) hhi X (by
        convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails

private theorem cert7 (p : ℝ) (hlo : (13/4 : ℝ)≤p) (hhi : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (affineFrameK (13/4 : ℝ) (118099/100000 : ℝ) (19/5 : ℝ) p) (affineFrameA (13/4 : ℝ) (37761/50000 : ℝ) (11/4 : ℝ) p) (71317/100000 : ℝ) X ![![0,1,2],![1,0,2],![2,1,0]] (fun _ _ => true))
    (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  by_cases cut0 : p≤(131/40 : ℝ)
  · by_cases cut1 : p≤(261/80 : ℝ)
    · by_cases cut2 : p≤(521/160 : ℝ)
      · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
          (show (13/4 : ℝ)≤(13/4 : ℝ) by norm_num) hlo (by norm_num) (by norm_num) hFrame
        exact middlePrimal_replay_relativeHlawka320Band1BoxCap560011 p hlo cut2 X (by
          convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
      · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
          (show (13/4 : ℝ)≤(521/160 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut2)) (by norm_num) (by norm_num) hFrame
        exact middlePrimal_replay_relativeHlawka320Band1BoxCap560181 p (le_of_lt (lt_of_not_ge cut2)) cut1 X (by
          convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
    · by_cases cut2 : p≤(523/160 : ℝ)
      · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
          (show (13/4 : ℝ)≤(261/80 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut1)) (by norm_num) (by norm_num) hFrame
        exact middlePrimal_replay_relativeHlawka320Band1BoxCap560261 p (le_of_lt (lt_of_not_ge cut1)) cut2 X (by
          convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
      · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
          (show (13/4 : ℝ)≤(523/160 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut2)) (by norm_num) (by norm_num) hFrame
        exact middlePrimal_replay_relativeHlawka320Band1BoxCap560361 p (le_of_lt (lt_of_not_ge cut2)) cut0 X (by
          convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
  · by_cases cut1 : p≤(263/80 : ℝ)
    · by_cases cut2 : p≤(105/32 : ℝ)
      · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
          (show (13/4 : ℝ)≤(131/40 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut0)) (by norm_num) (by norm_num) hFrame
        exact middlePrimal_replay_relativeHlawka320Band1BoxCap560431 p (le_of_lt (lt_of_not_ge cut0)) cut2 X (by
          convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
      · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
          (show (13/4 : ℝ)≤(105/32 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut2)) (by norm_num) (by norm_num) hFrame
        exact middlePrimal_replay_relativeHlawka320Band1BoxCap560561 p (le_of_lt (lt_of_not_ge cut2)) cut1 X (by
          convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
    · by_cases cut2 : p≤(527/160 : ℝ)
      · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
          (show (13/4 : ℝ)≤(263/80 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut1)) (by norm_num) (by norm_num) hFrame
        exact middlePrimal_replay_relativeHlawka320Band1BoxCap560631 p (le_of_lt (lt_of_not_ge cut1)) cut2 X (by
          convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
      · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
          (show (13/4 : ℝ)≤(527/160 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut2)) (by norm_num) (by norm_num) hFrame
        exact middlePrimal_replay_relativeHlawka320Band1BoxCap560731 p (le_of_lt (lt_of_not_ge cut2)) hhi X (by
          convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails

private theorem cert8 (p : ℝ) (hlo : (13/4 : ℝ)≤p) (hhi : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (affineFrameK (13/4 : ℝ) (118099/100000 : ℝ) (19/5 : ℝ) p) (affineFrameA (13/4 : ℝ) (37761/50000 : ℝ) (11/4 : ℝ) p) (71317/100000 : ℝ) X ![![0,1,2],![1,2,0],![2,0,1]] (fun _ _ => true))
    (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  by_cases cut0 : p≤(131/40 : ℝ)
  · by_cases cut1 : p≤(261/80 : ℝ)
    · by_cases cut2 : p≤(521/160 : ℝ)
      · by_cases cut3 : p≤(1041/320 : ℝ)
        · by_cases cut4 : p≤(2081/640 : ℝ)
          · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
              (show (13/4 : ℝ)≤(13/4 : ℝ) by norm_num) hlo (by norm_num) (by norm_num) hFrame
            exact middlePrimal_replay_relativeHlawka320Band1BoxCap560002 p hlo cut4 X (by
              convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
          · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
              (show (13/4 : ℝ)≤(2081/640 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut4)) (by norm_num) (by norm_num) hFrame
            exact middlePrimal_replay_relativeHlawka320Band1BoxCap560102 p (le_of_lt (lt_of_not_ge cut4)) cut3 X (by
              convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
        · by_cases cut4 : p≤(2083/640 : ℝ)
          · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
              (show (13/4 : ℝ)≤(1041/320 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut3)) (by norm_num) (by norm_num) hFrame
            exact middlePrimal_replay_relativeHlawka320Band1BoxCap560122 p (le_of_lt (lt_of_not_ge cut3)) cut4 X (by
              convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
          · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
              (show (13/4 : ℝ)≤(2083/640 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut4)) (by norm_num) (by norm_num) hFrame
            exact middlePrimal_replay_relativeHlawka320Band1BoxCap560142 p (le_of_lt (lt_of_not_ge cut4)) cut2 X (by
              convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
      · by_cases cut3 : p≤(1043/320 : ℝ)
        · by_cases cut4 : p≤(417/128 : ℝ)
          · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
              (show (13/4 : ℝ)≤(521/160 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut2)) (by norm_num) (by norm_num) hFrame
            exact middlePrimal_replay_relativeHlawka320Band1BoxCap560162 p (le_of_lt (lt_of_not_ge cut2)) cut4 X (by
              convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
          · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
              (show (13/4 : ℝ)≤(417/128 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut4)) (by norm_num) (by norm_num) hFrame
            exact middlePrimal_replay_relativeHlawka320Band1BoxCap560212 p (le_of_lt (lt_of_not_ge cut4)) cut3 X (by
              convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
        · by_cases cut4 : p≤(2087/640 : ℝ)
          · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
              (show (13/4 : ℝ)≤(1043/320 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut3)) (by norm_num) (by norm_num) hFrame
            exact middlePrimal_replay_relativeHlawka320Band1BoxCap560222 p (le_of_lt (lt_of_not_ge cut3)) cut4 X (by
              convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
          · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
              (show (13/4 : ℝ)≤(2087/640 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut4)) (by norm_num) (by norm_num) hFrame
            exact middlePrimal_replay_relativeHlawka320Band1BoxCap560242 p (le_of_lt (lt_of_not_ge cut4)) cut1 X (by
              convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
    · by_cases cut2 : p≤(523/160 : ℝ)
      · by_cases cut3 : p≤(209/64 : ℝ)
        · by_cases cut4 : p≤(2089/640 : ℝ)
          · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
              (show (13/4 : ℝ)≤(261/80 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut1)) (by norm_num) (by norm_num) hFrame
            exact middlePrimal_replay_relativeHlawka320Band1BoxCap560252 p (le_of_lt (lt_of_not_ge cut1)) cut4 X (by
              convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
          · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
              (show (13/4 : ℝ)≤(2089/640 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut4)) (by norm_num) (by norm_num) hFrame
            exact middlePrimal_replay_relativeHlawka320Band1BoxCap560322 p (le_of_lt (lt_of_not_ge cut4)) cut3 X (by
              convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
        · by_cases cut4 : p≤(2091/640 : ℝ)
          · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
              (show (13/4 : ℝ)≤(209/64 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut3)) (by norm_num) (by norm_num) hFrame
            exact middlePrimal_replay_relativeHlawka320Band1BoxCap560332 p (le_of_lt (lt_of_not_ge cut3)) cut4 X (by
              convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
          · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
              (show (13/4 : ℝ)≤(2091/640 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut4)) (by norm_num) (by norm_num) hFrame
            exact middlePrimal_replay_relativeHlawka320Band1BoxCap560342 p (le_of_lt (lt_of_not_ge cut4)) cut2 X (by
              convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
      · by_cases cut3 : p≤(1047/320 : ℝ)
        · by_cases cut4 : p≤(2093/640 : ℝ)
          · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
              (show (13/4 : ℝ)≤(523/160 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut2)) (by norm_num) (by norm_num) hFrame
            exact middlePrimal_replay_relativeHlawka320Band1BoxCap560352 p (le_of_lt (lt_of_not_ge cut2)) cut4 X (by
              convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
          · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
              (show (13/4 : ℝ)≤(2093/640 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut4)) (by norm_num) (by norm_num) hFrame
            exact middlePrimal_replay_relativeHlawka320Band1BoxCap560392 p (le_of_lt (lt_of_not_ge cut4)) cut3 X (by
              convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
        · by_cases cut4 : p≤(419/128 : ℝ)
          · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
              (show (13/4 : ℝ)≤(1047/320 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut3)) (by norm_num) (by norm_num) hFrame
            exact middlePrimal_replay_relativeHlawka320Band1BoxCap560402 p (le_of_lt (lt_of_not_ge cut3)) cut4 X (by
              convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
          · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
              (show (13/4 : ℝ)≤(419/128 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut4)) (by norm_num) (by norm_num) hFrame
            exact middlePrimal_replay_relativeHlawka320Band1BoxCap560412 p (le_of_lt (lt_of_not_ge cut4)) cut0 X (by
              convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
  · by_cases cut1 : p≤(263/80 : ℝ)
    · by_cases cut2 : p≤(105/32 : ℝ)
      · by_cases cut3 : p≤(1049/320 : ℝ)
        · by_cases cut4 : p≤(2097/640 : ℝ)
          · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
              (show (13/4 : ℝ)≤(131/40 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut0)) (by norm_num) (by norm_num) hFrame
            exact middlePrimal_replay_relativeHlawka320Band1BoxCap560422 p (le_of_lt (lt_of_not_ge cut0)) cut4 X (by
              convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
          · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
              (show (13/4 : ℝ)≤(2097/640 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut4)) (by norm_num) (by norm_num) hFrame
            exact middlePrimal_replay_relativeHlawka320Band1BoxCap560522 p (le_of_lt (lt_of_not_ge cut4)) cut3 X (by
              convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
        · by_cases cut4 : p≤(2099/640 : ℝ)
          · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
              (show (13/4 : ℝ)≤(1049/320 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut3)) (by norm_num) (by norm_num) hFrame
            exact middlePrimal_replay_relativeHlawka320Band1BoxCap560532 p (le_of_lt (lt_of_not_ge cut3)) cut4 X (by
              convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
          · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
              (show (13/4 : ℝ)≤(2099/640 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut4)) (by norm_num) (by norm_num) hFrame
            exact middlePrimal_replay_relativeHlawka320Band1BoxCap560542 p (le_of_lt (lt_of_not_ge cut4)) cut2 X (by
              convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
      · by_cases cut3 : p≤(1051/320 : ℝ)
        · by_cases cut4 : p≤(2101/640 : ℝ)
          · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
              (show (13/4 : ℝ)≤(105/32 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut2)) (by norm_num) (by norm_num) hFrame
            exact middlePrimal_replay_relativeHlawka320Band1BoxCap560552 p (le_of_lt (lt_of_not_ge cut2)) cut4 X (by
              convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
          · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
              (show (13/4 : ℝ)≤(2101/640 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut4)) (by norm_num) (by norm_num) hFrame
            exact middlePrimal_replay_relativeHlawka320Band1BoxCap560592 p (le_of_lt (lt_of_not_ge cut4)) cut3 X (by
              convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
        · by_cases cut4 : p≤(2103/640 : ℝ)
          · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
              (show (13/4 : ℝ)≤(1051/320 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut3)) (by norm_num) (by norm_num) hFrame
            exact middlePrimal_replay_relativeHlawka320Band1BoxCap560602 p (le_of_lt (lt_of_not_ge cut3)) cut4 X (by
              convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
          · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
              (show (13/4 : ℝ)≤(2103/640 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut4)) (by norm_num) (by norm_num) hFrame
            exact middlePrimal_replay_relativeHlawka320Band1BoxCap560612 p (le_of_lt (lt_of_not_ge cut4)) cut1 X (by
              convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
    · by_cases cut2 : p≤(527/160 : ℝ)
      · by_cases cut3 : p≤(1053/320 : ℝ)
        · by_cases cut4 : p≤(421/128 : ℝ)
          · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
              (show (13/4 : ℝ)≤(263/80 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut1)) (by norm_num) (by norm_num) hFrame
            exact middlePrimal_replay_relativeHlawka320Band1BoxCap560622 p (le_of_lt (lt_of_not_ge cut1)) cut4 X (by
              convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
          · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
              (show (13/4 : ℝ)≤(421/128 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut4)) (by norm_num) (by norm_num) hFrame
            exact middlePrimal_replay_relativeHlawka320Band1BoxCap560692 p (le_of_lt (lt_of_not_ge cut4)) cut3 X (by
              convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
        · by_cases cut4 : p≤(2107/640 : ℝ)
          · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
              (show (13/4 : ℝ)≤(1053/320 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut3)) (by norm_num) (by norm_num) hFrame
            exact middlePrimal_replay_relativeHlawka320Band1BoxCap560702 p (le_of_lt (lt_of_not_ge cut3)) cut4 X (by
              convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
          · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
              (show (13/4 : ℝ)≤(2107/640 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut4)) (by norm_num) (by norm_num) hFrame
            exact middlePrimal_replay_relativeHlawka320Band1BoxCap560712 p (le_of_lt (lt_of_not_ge cut4)) cut2 X (by
              convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
      · by_cases cut3 : p≤(211/64 : ℝ)
        · by_cases cut4 : p≤(2109/640 : ℝ)
          · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
              (show (13/4 : ℝ)≤(527/160 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut2)) (by norm_num) (by norm_num) hFrame
            exact middlePrimal_replay_relativeHlawka320Band1BoxCap560722 p (le_of_lt (lt_of_not_ge cut2)) cut4 X (by
              convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
          · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
              (show (13/4 : ℝ)≤(2109/640 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut4)) (by norm_num) (by norm_num) hFrame
            exact middlePrimal_replay_relativeHlawka320Band1BoxCap560772 p (le_of_lt (lt_of_not_ge cut4)) cut3 X (by
              convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
        · by_cases cut4 : p≤(2111/640 : ℝ)
          · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
              (show (13/4 : ℝ)≤(211/64 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut3)) (by norm_num) (by norm_num) hFrame
            exact middlePrimal_replay_relativeHlawka320Band1BoxCap560782 p (le_of_lt (lt_of_not_ge cut3)) cut4 X (by
              convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
          · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
              (show (13/4 : ℝ)≤(2111/640 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut4)) (by norm_num) (by norm_num) hFrame
            exact middlePrimal_replay_relativeHlawka320Band1BoxCap560792 p (le_of_lt (lt_of_not_ge cut4)) hhi X (by
              convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails

private theorem cert9 (p : ℝ) (hlo : (13/4 : ℝ)≤p) (hhi : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (affineFrameK (13/4 : ℝ) (118099/100000 : ℝ) (19/5 : ℝ) p) (affineFrameA (13/4 : ℝ) (37761/50000 : ℝ) (11/4 : ℝ) p) (71317/100000 : ℝ) X ![![0,1,2],![1,2,0],![2,0,1]] (fun _ _ => true))
    (hEscape : (-41/50 : ℝ)*X 0 0 + (-7/80 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  by_cases cut0 : p≤(131/40 : ℝ)
  · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
      (show (13/4 : ℝ)≤(13/4 : ℝ) by norm_num) hlo (by norm_num) (by norm_num) hFrame
    exact middlePrimal_replay_relativeHlawka320Band1BoxCap560071 p hlo cut0 X (by
      convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
  · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
      (show (13/4 : ℝ)≤(131/40 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut0)) (by norm_num) (by norm_num) hFrame
    exact middlePrimal_replay_relativeHlawka320Band1BoxCap560491 p (le_of_lt (lt_of_not_ge cut0)) hhi X (by
      convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails

private theorem cert10 (p : ℝ) (hlo : (13/4 : ℝ)≤p) (hhi : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (affineFrameK (13/4 : ℝ) (118099/100000 : ℝ) (19/5 : ℝ) p) (affineFrameA (13/4 : ℝ) (37761/50000 : ℝ) (11/4 : ℝ) p) (71317/100000 : ℝ) X ![![0,1,2],![1,2,0],![2,0,1]] (fun _ _ => true))
    (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  by_cases cut0 : p≤(131/40 : ℝ)
  · by_cases cut1 : p≤(261/80 : ℝ)
    · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
        (show (13/4 : ℝ)≤(13/4 : ℝ) by norm_num) hlo (by norm_num) (by norm_num) hFrame
      exact middlePrimal_replay_relativeHlawka320Band1BoxCap560050 p hlo cut1 X (by
        convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
    · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
        (show (13/4 : ℝ)≤(261/80 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut1)) (by norm_num) (by norm_num) hFrame
      exact middlePrimal_replay_relativeHlawka320Band1BoxCap560300 p (le_of_lt (lt_of_not_ge cut1)) cut0 X (by
        convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
  · by_cases cut1 : p≤(263/80 : ℝ)
    · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
        (show (13/4 : ℝ)≤(131/40 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut0)) (by norm_num) (by norm_num) hFrame
      exact middlePrimal_replay_relativeHlawka320Band1BoxCap560470 p (le_of_lt (lt_of_not_ge cut0)) cut1 X (by
        convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
    · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
        (show (13/4 : ℝ)≤(263/80 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut1)) (by norm_num) (by norm_num) hFrame
      exact middlePrimal_replay_relativeHlawka320Band1BoxCap560670 p (le_of_lt (lt_of_not_ge cut1)) hhi X (by
        convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails

private theorem cert11 (p : ℝ) (hlo : (13/4 : ℝ)≤p) (hhi : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (affineFrameK (13/4 : ℝ) (118099/100000 : ℝ) (19/5 : ℝ) p) (affineFrameA (13/4 : ℝ) (37761/50000 : ℝ) (11/4 : ℝ) p) (71317/100000 : ℝ) X ![![0,1,2],![1,2,0],![2,0,1]] (fun _ _ => true))
    (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  by_cases cut0 : p≤(131/40 : ℝ)
  · by_cases cut1 : p≤(261/80 : ℝ)
    · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
        (show (13/4 : ℝ)≤(13/4 : ℝ) by norm_num) hlo (by norm_num) (by norm_num) hFrame
      exact middlePrimal_replay_relativeHlawka320Band1BoxCap560051 p hlo cut1 X (by
        convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
    · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
        (show (13/4 : ℝ)≤(261/80 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut1)) (by norm_num) (by norm_num) hFrame
      exact middlePrimal_replay_relativeHlawka320Band1BoxCap560301 p (le_of_lt (lt_of_not_ge cut1)) cut0 X (by
        convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
  · by_cases cut1 : p≤(263/80 : ℝ)
    · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
        (show (13/4 : ℝ)≤(131/40 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut0)) (by norm_num) (by norm_num) hFrame
      exact middlePrimal_replay_relativeHlawka320Band1BoxCap560471 p (le_of_lt (lt_of_not_ge cut0)) cut1 X (by
        convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
    · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
        (show (13/4 : ℝ)≤(263/80 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut1)) (by norm_num) (by norm_num) hFrame
      exact middlePrimal_replay_relativeHlawka320Band1BoxCap560671 p (le_of_lt (lt_of_not_ge cut1)) hhi X (by
        convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails

private theorem cert12 (p : ℝ) (hlo : (13/4 : ℝ)≤p) (hhi : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (affineFrameK (13/4 : ℝ) (118099/100000 : ℝ) (19/5 : ℝ) p) (affineFrameA (13/4 : ℝ) (37761/50000 : ℝ) (11/4 : ℝ) p) (71317/100000 : ℝ) X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true))
    (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  by_cases cut0 : p≤(131/40 : ℝ)
  · by_cases cut1 : p≤(261/80 : ℝ)
    · by_cases cut2 : p≤(521/160 : ℝ)
      · by_cases cut3 : p≤(1041/320 : ℝ)
        · by_cases cut4 : p≤(2081/640 : ℝ)
          · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
              (show (13/4 : ℝ)≤(13/4 : ℝ) by norm_num) hlo (by norm_num) (by norm_num) hFrame
            exact middlePrimal_replay_relativeHlawka320Band1BoxCap560003 p hlo cut4 X (by
              convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
          · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
              (show (13/4 : ℝ)≤(2081/640 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut4)) (by norm_num) (by norm_num) hFrame
            exact middlePrimal_replay_relativeHlawka320Band1BoxCap560110 p (le_of_lt (lt_of_not_ge cut4)) cut3 X (by
              convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
        · by_cases cut4 : p≤(2083/640 : ℝ)
          · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
              (show (13/4 : ℝ)≤(1041/320 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut3)) (by norm_num) (by norm_num) hFrame
            exact middlePrimal_replay_relativeHlawka320Band1BoxCap560130 p (le_of_lt (lt_of_not_ge cut3)) cut4 X (by
              convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
          · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
              (show (13/4 : ℝ)≤(2083/640 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut4)) (by norm_num) (by norm_num) hFrame
            exact middlePrimal_replay_relativeHlawka320Band1BoxCap560150 p (le_of_lt (lt_of_not_ge cut4)) cut2 X (by
              convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
      · by_cases cut3 : p≤(1043/320 : ℝ)
        · by_cases cut4 : p≤(417/128 : ℝ)
          · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
              (show (13/4 : ℝ)≤(521/160 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut2)) (by norm_num) (by norm_num) hFrame
            exact middlePrimal_replay_relativeHlawka320Band1BoxCap560170 p (le_of_lt (lt_of_not_ge cut2)) cut4 X (by
              convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
          · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
              (show (13/4 : ℝ)≤(417/128 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut4)) (by norm_num) (by norm_num) hFrame
            exact middlePrimal_replay_relativeHlawka320Band1BoxCap560213 p (le_of_lt (lt_of_not_ge cut4)) cut3 X (by
              convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
        · by_cases cut4 : p≤(2087/640 : ℝ)
          · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
              (show (13/4 : ℝ)≤(1043/320 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut3)) (by norm_num) (by norm_num) hFrame
            exact middlePrimal_replay_relativeHlawka320Band1BoxCap560230 p (le_of_lt (lt_of_not_ge cut3)) cut4 X (by
              convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
          · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
              (show (13/4 : ℝ)≤(2087/640 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut4)) (by norm_num) (by norm_num) hFrame
            exact middlePrimal_replay_relativeHlawka320Band1BoxCap560243 p (le_of_lt (lt_of_not_ge cut4)) cut1 X (by
              convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
    · by_cases cut2 : p≤(523/160 : ℝ)
      · by_cases cut3 : p≤(209/64 : ℝ)
        · by_cases cut4 : p≤(2089/640 : ℝ)
          · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
              (show (13/4 : ℝ)≤(261/80 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut1)) (by norm_num) (by norm_num) hFrame
            exact middlePrimal_replay_relativeHlawka320Band1BoxCap560253 p (le_of_lt (lt_of_not_ge cut1)) cut4 X (by
              convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
          · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
              (show (13/4 : ℝ)≤(2089/640 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut4)) (by norm_num) (by norm_num) hFrame
            exact middlePrimal_replay_relativeHlawka320Band1BoxCap560323 p (le_of_lt (lt_of_not_ge cut4)) cut3 X (by
              convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
        · by_cases cut4 : p≤(2091/640 : ℝ)
          · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
              (show (13/4 : ℝ)≤(209/64 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut3)) (by norm_num) (by norm_num) hFrame
            exact middlePrimal_replay_relativeHlawka320Band1BoxCap560333 p (le_of_lt (lt_of_not_ge cut3)) cut4 X (by
              convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
          · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
              (show (13/4 : ℝ)≤(2091/640 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut4)) (by norm_num) (by norm_num) hFrame
            exact middlePrimal_replay_relativeHlawka320Band1BoxCap560343 p (le_of_lt (lt_of_not_ge cut4)) cut2 X (by
              convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
      · by_cases cut3 : p≤(1047/320 : ℝ)
        · by_cases cut4 : p≤(2093/640 : ℝ)
          · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
              (show (13/4 : ℝ)≤(523/160 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut2)) (by norm_num) (by norm_num) hFrame
            exact middlePrimal_replay_relativeHlawka320Band1BoxCap560353 p (le_of_lt (lt_of_not_ge cut2)) cut4 X (by
              convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
          · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
              (show (13/4 : ℝ)≤(2093/640 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut4)) (by norm_num) (by norm_num) hFrame
            exact middlePrimal_replay_relativeHlawka320Band1BoxCap560393 p (le_of_lt (lt_of_not_ge cut4)) cut3 X (by
              convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
        · by_cases cut4 : p≤(419/128 : ℝ)
          · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
              (show (13/4 : ℝ)≤(1047/320 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut3)) (by norm_num) (by norm_num) hFrame
            exact middlePrimal_replay_relativeHlawka320Band1BoxCap560403 p (le_of_lt (lt_of_not_ge cut3)) cut4 X (by
              convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
          · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
              (show (13/4 : ℝ)≤(419/128 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut4)) (by norm_num) (by norm_num) hFrame
            exact middlePrimal_replay_relativeHlawka320Band1BoxCap560413 p (le_of_lt (lt_of_not_ge cut4)) cut0 X (by
              convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
  · by_cases cut1 : p≤(263/80 : ℝ)
    · by_cases cut2 : p≤(105/32 : ℝ)
      · by_cases cut3 : p≤(1049/320 : ℝ)
        · by_cases cut4 : p≤(2097/640 : ℝ)
          · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
              (show (13/4 : ℝ)≤(131/40 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut0)) (by norm_num) (by norm_num) hFrame
            exact middlePrimal_replay_relativeHlawka320Band1BoxCap560423 p (le_of_lt (lt_of_not_ge cut0)) cut4 X (by
              convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
          · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
              (show (13/4 : ℝ)≤(2097/640 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut4)) (by norm_num) (by norm_num) hFrame
            exact middlePrimal_replay_relativeHlawka320Band1BoxCap560523 p (le_of_lt (lt_of_not_ge cut4)) cut3 X (by
              convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
        · by_cases cut4 : p≤(2099/640 : ℝ)
          · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
              (show (13/4 : ℝ)≤(1049/320 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut3)) (by norm_num) (by norm_num) hFrame
            exact middlePrimal_replay_relativeHlawka320Band1BoxCap560533 p (le_of_lt (lt_of_not_ge cut3)) cut4 X (by
              convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
          · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
              (show (13/4 : ℝ)≤(2099/640 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut4)) (by norm_num) (by norm_num) hFrame
            exact middlePrimal_replay_relativeHlawka320Band1BoxCap560543 p (le_of_lt (lt_of_not_ge cut4)) cut2 X (by
              convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
      · by_cases cut3 : p≤(1051/320 : ℝ)
        · by_cases cut4 : p≤(2101/640 : ℝ)
          · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
              (show (13/4 : ℝ)≤(105/32 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut2)) (by norm_num) (by norm_num) hFrame
            exact middlePrimal_replay_relativeHlawka320Band1BoxCap560553 p (le_of_lt (lt_of_not_ge cut2)) cut4 X (by
              convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
          · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
              (show (13/4 : ℝ)≤(2101/640 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut4)) (by norm_num) (by norm_num) hFrame
            exact middlePrimal_replay_relativeHlawka320Band1BoxCap560593 p (le_of_lt (lt_of_not_ge cut4)) cut3 X (by
              convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
        · by_cases cut4 : p≤(2103/640 : ℝ)
          · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
              (show (13/4 : ℝ)≤(1051/320 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut3)) (by norm_num) (by norm_num) hFrame
            exact middlePrimal_replay_relativeHlawka320Band1BoxCap560603 p (le_of_lt (lt_of_not_ge cut3)) cut4 X (by
              convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
          · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
              (show (13/4 : ℝ)≤(2103/640 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut4)) (by norm_num) (by norm_num) hFrame
            exact middlePrimal_replay_relativeHlawka320Band1BoxCap560613 p (le_of_lt (lt_of_not_ge cut4)) cut1 X (by
              convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
    · by_cases cut2 : p≤(527/160 : ℝ)
      · by_cases cut3 : p≤(1053/320 : ℝ)
        · by_cases cut4 : p≤(421/128 : ℝ)
          · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
              (show (13/4 : ℝ)≤(263/80 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut1)) (by norm_num) (by norm_num) hFrame
            exact middlePrimal_replay_relativeHlawka320Band1BoxCap560623 p (le_of_lt (lt_of_not_ge cut1)) cut4 X (by
              convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
          · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
              (show (13/4 : ℝ)≤(421/128 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut4)) (by norm_num) (by norm_num) hFrame
            exact middlePrimal_replay_relativeHlawka320Band1BoxCap560693 p (le_of_lt (lt_of_not_ge cut4)) cut3 X (by
              convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
        · by_cases cut4 : p≤(2107/640 : ℝ)
          · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
              (show (13/4 : ℝ)≤(1053/320 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut3)) (by norm_num) (by norm_num) hFrame
            exact middlePrimal_replay_relativeHlawka320Band1BoxCap560703 p (le_of_lt (lt_of_not_ge cut3)) cut4 X (by
              convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
          · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
              (show (13/4 : ℝ)≤(2107/640 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut4)) (by norm_num) (by norm_num) hFrame
            exact middlePrimal_replay_relativeHlawka320Band1BoxCap560713 p (le_of_lt (lt_of_not_ge cut4)) cut2 X (by
              convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
      · by_cases cut3 : p≤(211/64 : ℝ)
        · by_cases cut4 : p≤(2109/640 : ℝ)
          · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
              (show (13/4 : ℝ)≤(527/160 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut2)) (by norm_num) (by norm_num) hFrame
            exact middlePrimal_replay_relativeHlawka320Band1BoxCap560723 p (le_of_lt (lt_of_not_ge cut2)) cut4 X (by
              convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
          · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
              (show (13/4 : ℝ)≤(2109/640 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut4)) (by norm_num) (by norm_num) hFrame
            exact middlePrimal_replay_relativeHlawka320Band1BoxCap560773 p (le_of_lt (lt_of_not_ge cut4)) cut3 X (by
              convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
        · by_cases cut4 : p≤(2111/640 : ℝ)
          · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
              (show (13/4 : ℝ)≤(211/64 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut3)) (by norm_num) (by norm_num) hFrame
            exact middlePrimal_replay_relativeHlawka320Band1BoxCap560783 p (le_of_lt (lt_of_not_ge cut3)) cut4 X (by
              convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
          · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
              (show (13/4 : ℝ)≤(2111/640 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut4)) (by norm_num) (by norm_num) hFrame
            exact middlePrimal_replay_relativeHlawka320Band1BoxCap560793 p (le_of_lt (lt_of_not_ge cut4)) hhi X (by
              convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails

private theorem cert13 (p : ℝ) (hlo : (13/4 : ℝ)≤p) (hhi : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (affineFrameK (13/4 : ℝ) (118099/100000 : ℝ) (19/5 : ℝ) p) (affineFrameA (13/4 : ℝ) (37761/50000 : ℝ) (11/4 : ℝ) p) (71317/100000 : ℝ) X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true))
    (hEscape : (-41/50 : ℝ)*X 0 0 + (-7/80 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  by_cases cut0 : p≤(131/40 : ℝ)
  · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
      (show (13/4 : ℝ)≤(13/4 : ℝ) by norm_num) hlo (by norm_num) (by norm_num) hFrame
    exact middlePrimal_replay_relativeHlawka320Band1BoxCap560080 p hlo cut0 X (by
      convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
  · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
      (show (13/4 : ℝ)≤(131/40 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut0)) (by norm_num) (by norm_num) hFrame
    exact middlePrimal_replay_relativeHlawka320Band1BoxCap560500 p (le_of_lt (lt_of_not_ge cut0)) hhi X (by
      convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails

private theorem cert14 (p : ℝ) (hlo : (13/4 : ℝ)≤p) (hhi : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (affineFrameK (13/4 : ℝ) (118099/100000 : ℝ) (19/5 : ℝ) p) (affineFrameA (13/4 : ℝ) (37761/50000 : ℝ) (11/4 : ℝ) p) (71317/100000 : ℝ) X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true))
    (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  by_cases cut0 : p≤(131/40 : ℝ)
  · by_cases cut1 : p≤(261/80 : ℝ)
    · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
        (show (13/4 : ℝ)≤(13/4 : ℝ) by norm_num) hlo (by norm_num) (by norm_num) hFrame
      exact middlePrimal_replay_relativeHlawka320Band1BoxCap560052 p hlo cut1 X (by
        convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
    · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
        (show (13/4 : ℝ)≤(261/80 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut1)) (by norm_num) (by norm_num) hFrame
      exact middlePrimal_replay_relativeHlawka320Band1BoxCap560302 p (le_of_lt (lt_of_not_ge cut1)) cut0 X (by
        convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
  · by_cases cut1 : p≤(263/80 : ℝ)
    · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
        (show (13/4 : ℝ)≤(131/40 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut0)) (by norm_num) (by norm_num) hFrame
      exact middlePrimal_replay_relativeHlawka320Band1BoxCap560472 p (le_of_lt (lt_of_not_ge cut0)) cut1 X (by
        convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
    · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
        (show (13/4 : ℝ)≤(263/80 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut1)) (by norm_num) (by norm_num) hFrame
      exact middlePrimal_replay_relativeHlawka320Band1BoxCap560672 p (le_of_lt (lt_of_not_ge cut1)) hhi X (by
        convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails

private theorem cert15 (p : ℝ) (hlo : (13/4 : ℝ)≤p) (hhi : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (affineFrameK (13/4 : ℝ) (118099/100000 : ℝ) (19/5 : ℝ) p) (affineFrameA (13/4 : ℝ) (37761/50000 : ℝ) (11/4 : ℝ) p) (71317/100000 : ℝ) X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true))
    (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  by_cases cut0 : p≤(131/40 : ℝ)
  · by_cases cut1 : p≤(261/80 : ℝ)
    · by_cases cut2 : p≤(521/160 : ℝ)
      · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
          (show (13/4 : ℝ)≤(13/4 : ℝ) by norm_num) hlo (by norm_num) (by norm_num) hFrame
        exact middlePrimal_replay_relativeHlawka320Band1BoxCap560012 p hlo cut2 X (by
          convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
      · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
          (show (13/4 : ℝ)≤(521/160 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut2)) (by norm_num) (by norm_num) hFrame
        exact middlePrimal_replay_relativeHlawka320Band1BoxCap560182 p (le_of_lt (lt_of_not_ge cut2)) cut1 X (by
          convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
    · by_cases cut2 : p≤(523/160 : ℝ)
      · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
          (show (13/4 : ℝ)≤(261/80 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut1)) (by norm_num) (by norm_num) hFrame
        exact middlePrimal_replay_relativeHlawka320Band1BoxCap560262 p (le_of_lt (lt_of_not_ge cut1)) cut2 X (by
          convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
      · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
          (show (13/4 : ℝ)≤(523/160 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut2)) (by norm_num) (by norm_num) hFrame
        exact middlePrimal_replay_relativeHlawka320Band1BoxCap560362 p (le_of_lt (lt_of_not_ge cut2)) cut0 X (by
          convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
  · by_cases cut1 : p≤(263/80 : ℝ)
    · by_cases cut2 : p≤(105/32 : ℝ)
      · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
          (show (13/4 : ℝ)≤(131/40 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut0)) (by norm_num) (by norm_num) hFrame
        exact middlePrimal_replay_relativeHlawka320Band1BoxCap560432 p (le_of_lt (lt_of_not_ge cut0)) cut2 X (by
          convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
      · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
          (show (13/4 : ℝ)≤(105/32 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut2)) (by norm_num) (by norm_num) hFrame
        exact middlePrimal_replay_relativeHlawka320Band1BoxCap560562 p (le_of_lt (lt_of_not_ge cut2)) cut1 X (by
          convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
    · by_cases cut2 : p≤(527/160 : ℝ)
      · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
          (show (13/4 : ℝ)≤(263/80 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut1)) (by norm_num) (by norm_num) hFrame
        exact middlePrimal_replay_relativeHlawka320Band1BoxCap560640 p (le_of_lt (lt_of_not_ge cut1)) cut2 X (by
          convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
      · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
          (show (13/4 : ℝ)≤(527/160 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut2)) (by norm_num) (by norm_num) hFrame
        exact middlePrimal_replay_relativeHlawka320Band1BoxCap560740 p (le_of_lt (lt_of_not_ge cut2)) hhi X (by
          convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails

private theorem cert16 (p : ℝ) (hlo : (13/4 : ℝ)≤p) (hhi : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (affineFrameK (13/4 : ℝ) (118099/100000 : ℝ) (19/5 : ℝ) p) (affineFrameA (13/4 : ℝ) (37761/50000 : ℝ) (11/4 : ℝ) p) (71317/100000 : ℝ) X ![![0,2,1],![1,0,2],![2,0,1]] (fun _ _ => true))
    (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  by_cases cut0 : p≤(131/40 : ℝ)
  · by_cases cut1 : p≤(261/80 : ℝ)
    · by_cases cut2 : p≤(521/160 : ℝ)
      · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
          (show (13/4 : ℝ)≤(13/4 : ℝ) by norm_num) hlo (by norm_num) (by norm_num) hFrame
        exact middlePrimal_replay_relativeHlawka320Band1BoxCap560020 p hlo cut2 X (by
          convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
      · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
          (show (13/4 : ℝ)≤(521/160 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut2)) (by norm_num) (by norm_num) hFrame
        exact middlePrimal_replay_relativeHlawka320Band1BoxCap560190 p (le_of_lt (lt_of_not_ge cut2)) cut1 X (by
          convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
    · by_cases cut2 : p≤(523/160 : ℝ)
      · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
          (show (13/4 : ℝ)≤(261/80 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut1)) (by norm_num) (by norm_num) hFrame
        exact middlePrimal_replay_relativeHlawka320Band1BoxCap560270 p (le_of_lt (lt_of_not_ge cut1)) cut2 X (by
          convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
      · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
          (show (13/4 : ℝ)≤(523/160 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut2)) (by norm_num) (by norm_num) hFrame
        exact middlePrimal_replay_relativeHlawka320Band1BoxCap560370 p (le_of_lt (lt_of_not_ge cut2)) cut0 X (by
          convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
  · by_cases cut1 : p≤(263/80 : ℝ)
    · by_cases cut2 : p≤(105/32 : ℝ)
      · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
          (show (13/4 : ℝ)≤(131/40 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut0)) (by norm_num) (by norm_num) hFrame
        exact middlePrimal_replay_relativeHlawka320Band1BoxCap560440 p (le_of_lt (lt_of_not_ge cut0)) cut2 X (by
          convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
      · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
          (show (13/4 : ℝ)≤(105/32 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut2)) (by norm_num) (by norm_num) hFrame
        exact middlePrimal_replay_relativeHlawka320Band1BoxCap560570 p (le_of_lt (lt_of_not_ge cut2)) cut1 X (by
          convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
    · by_cases cut2 : p≤(527/160 : ℝ)
      · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
          (show (13/4 : ℝ)≤(263/80 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut1)) (by norm_num) (by norm_num) hFrame
        exact middlePrimal_replay_relativeHlawka320Band1BoxCap560641 p (le_of_lt (lt_of_not_ge cut1)) cut2 X (by
          convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
      · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
          (show (13/4 : ℝ)≤(527/160 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut2)) (by norm_num) (by norm_num) hFrame
        exact middlePrimal_replay_relativeHlawka320Band1BoxCap560741 p (le_of_lt (lt_of_not_ge cut2)) hhi X (by
          convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails

private theorem cert17 (p : ℝ) (hlo : (13/4 : ℝ)≤p) (hhi : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (affineFrameK (13/4 : ℝ) (118099/100000 : ℝ) (19/5 : ℝ) p) (affineFrameA (13/4 : ℝ) (37761/50000 : ℝ) (11/4 : ℝ) p) (71317/100000 : ℝ) X ![![0,2,1],![1,0,2],![2,0,1]] (fun _ _ => true))
    (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  by_cases cut0 : p≤(131/40 : ℝ)
  · by_cases cut1 : p≤(261/80 : ℝ)
    · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
        (show (13/4 : ℝ)≤(13/4 : ℝ) by norm_num) hlo (by norm_num) (by norm_num) hFrame
      exact middlePrimal_replay_relativeHlawka320Band1BoxCap560060 p hlo cut1 X (by
        convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
    · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
        (show (13/4 : ℝ)≤(261/80 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut1)) (by norm_num) (by norm_num) hFrame
      exact middlePrimal_replay_relativeHlawka320Band1BoxCap560310 p (le_of_lt (lt_of_not_ge cut1)) cut0 X (by
        convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
  · by_cases cut1 : p≤(263/80 : ℝ)
    · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
        (show (13/4 : ℝ)≤(131/40 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut0)) (by norm_num) (by norm_num) hFrame
      exact middlePrimal_replay_relativeHlawka320Band1BoxCap560480 p (le_of_lt (lt_of_not_ge cut0)) cut1 X (by
        convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
    · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
        (show (13/4 : ℝ)≤(263/80 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut1)) (by norm_num) (by norm_num) hFrame
      exact middlePrimal_replay_relativeHlawka320Band1BoxCap560680 p (le_of_lt (lt_of_not_ge cut1)) hhi X (by
        convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails

private theorem cert18 (p : ℝ) (hlo : (13/4 : ℝ)≤p) (hhi : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (affineFrameK (13/4 : ℝ) (118099/100000 : ℝ) (19/5 : ℝ) p) (affineFrameA (13/4 : ℝ) (37761/50000 : ℝ) (11/4 : ℝ) p) (71317/100000 : ℝ) X ![![0,2,1],![1,0,2],![2,1,0]] (fun _ _ => true))
    (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  by_cases cut0 : p≤(131/40 : ℝ)
  · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
      (show (13/4 : ℝ)≤(13/4 : ℝ) by norm_num) hlo (by norm_num) (by norm_num) hFrame
    exact middlePrimal_replay_relativeHlawka320Band1BoxCap560081 p hlo cut0 X (by
      convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
  · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
      (show (13/4 : ℝ)≤(131/40 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut0)) (by norm_num) (by norm_num) hFrame
    exact middlePrimal_replay_relativeHlawka320Band1BoxCap560501 p (le_of_lt (lt_of_not_ge cut0)) hhi X (by
      convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails

private theorem cert19 (p : ℝ) (hlo : (13/4 : ℝ)≤p) (hhi : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (affineFrameK (13/4 : ℝ) (118099/100000 : ℝ) (19/5 : ℝ) p) (affineFrameA (13/4 : ℝ) (37761/50000 : ℝ) (11/4 : ℝ) p) (71317/100000 : ℝ) X ![![0,2,1],![1,0,2],![2,1,0]] (fun _ _ => true))
    (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  by_cases cut0 : p≤(131/40 : ℝ)
  · by_cases cut1 : p≤(261/80 : ℝ)
    · by_cases cut2 : p≤(521/160 : ℝ)
      · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
          (show (13/4 : ℝ)≤(13/4 : ℝ) by norm_num) hlo (by norm_num) (by norm_num) hFrame
        exact middlePrimal_replay_relativeHlawka320Band1BoxCap560021 p hlo cut2 X (by
          convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
      · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
          (show (13/4 : ℝ)≤(521/160 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut2)) (by norm_num) (by norm_num) hFrame
        exact middlePrimal_replay_relativeHlawka320Band1BoxCap560191 p (le_of_lt (lt_of_not_ge cut2)) cut1 X (by
          convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
    · by_cases cut2 : p≤(523/160 : ℝ)
      · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
          (show (13/4 : ℝ)≤(261/80 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut1)) (by norm_num) (by norm_num) hFrame
        exact middlePrimal_replay_relativeHlawka320Band1BoxCap560271 p (le_of_lt (lt_of_not_ge cut1)) cut2 X (by
          convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
      · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
          (show (13/4 : ℝ)≤(523/160 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut2)) (by norm_num) (by norm_num) hFrame
        exact middlePrimal_replay_relativeHlawka320Band1BoxCap560371 p (le_of_lt (lt_of_not_ge cut2)) cut0 X (by
          convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
  · by_cases cut1 : p≤(263/80 : ℝ)
    · by_cases cut2 : p≤(105/32 : ℝ)
      · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
          (show (13/4 : ℝ)≤(131/40 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut0)) (by norm_num) (by norm_num) hFrame
        exact middlePrimal_replay_relativeHlawka320Band1BoxCap560441 p (le_of_lt (lt_of_not_ge cut0)) cut2 X (by
          convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
      · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
          (show (13/4 : ℝ)≤(105/32 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut2)) (by norm_num) (by norm_num) hFrame
        exact middlePrimal_replay_relativeHlawka320Band1BoxCap560571 p (le_of_lt (lt_of_not_ge cut2)) cut1 X (by
          convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
    · by_cases cut2 : p≤(527/160 : ℝ)
      · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
          (show (13/4 : ℝ)≤(263/80 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut1)) (by norm_num) (by norm_num) hFrame
        exact middlePrimal_replay_relativeHlawka320Band1BoxCap560642 p (le_of_lt (lt_of_not_ge cut1)) cut2 X (by
          convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
      · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
          (show (13/4 : ℝ)≤(527/160 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut2)) (by norm_num) (by norm_num) hFrame
        exact middlePrimal_replay_relativeHlawka320Band1BoxCap560742 p (le_of_lt (lt_of_not_ge cut2)) hhi X (by
          convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails

private theorem cert20 (p : ℝ) (hlo : (13/4 : ℝ)≤p) (hhi : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (affineFrameK (13/4 : ℝ) (118099/100000 : ℝ) (19/5 : ℝ) p) (affineFrameA (13/4 : ℝ) (37761/50000 : ℝ) (11/4 : ℝ) p) (71317/100000 : ℝ) X ![![0,2,1],![1,2,0],![2,0,1]] (fun _ _ => true))
    (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  by_cases cut0 : p≤(131/40 : ℝ)
  · by_cases cut1 : p≤(261/80 : ℝ)
    · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
        (show (13/4 : ℝ)≤(13/4 : ℝ) by norm_num) hlo (by norm_num) (by norm_num) hFrame
      exact middlePrimal_replay_relativeHlawka320Band1BoxCap560061 p hlo cut1 X (by
        convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
    · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
        (show (13/4 : ℝ)≤(261/80 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut1)) (by norm_num) (by norm_num) hFrame
      exact middlePrimal_replay_relativeHlawka320Band1BoxCap560311 p (le_of_lt (lt_of_not_ge cut1)) cut0 X (by
        convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
  · by_cases cut1 : p≤(263/80 : ℝ)
    · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
        (show (13/4 : ℝ)≤(131/40 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut0)) (by norm_num) (by norm_num) hFrame
      exact middlePrimal_replay_relativeHlawka320Band1BoxCap560481 p (le_of_lt (lt_of_not_ge cut0)) cut1 X (by
        convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
    · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
        (show (13/4 : ℝ)≤(263/80 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut1)) (by norm_num) (by norm_num) hFrame
      exact middlePrimal_replay_relativeHlawka320Band1BoxCap560681 p (le_of_lt (lt_of_not_ge cut1)) hhi X (by
        convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails

private theorem cert21 (p : ℝ) (hlo : (13/4 : ℝ)≤p) (hhi : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (affineFrameK (13/4 : ℝ) (118099/100000 : ℝ) (19/5 : ℝ) p) (affineFrameA (13/4 : ℝ) (37761/50000 : ℝ) (11/4 : ℝ) p) (71317/100000 : ℝ) X ![![0,2,1],![1,2,0],![2,0,1]] (fun _ _ => true))
    (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  by_cases cut0 : p≤(131/40 : ℝ)
  · by_cases cut1 : p≤(261/80 : ℝ)
    · by_cases cut2 : p≤(521/160 : ℝ)
      · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
          (show (13/4 : ℝ)≤(13/4 : ℝ) by norm_num) hlo (by norm_num) (by norm_num) hFrame
        exact middlePrimal_replay_relativeHlawka320Band1BoxCap560022 p hlo cut2 X (by
          convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
      · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
          (show (13/4 : ℝ)≤(521/160 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut2)) (by norm_num) (by norm_num) hFrame
        exact middlePrimal_replay_relativeHlawka320Band1BoxCap560192 p (le_of_lt (lt_of_not_ge cut2)) cut1 X (by
          convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
    · by_cases cut2 : p≤(523/160 : ℝ)
      · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
          (show (13/4 : ℝ)≤(261/80 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut1)) (by norm_num) (by norm_num) hFrame
        exact middlePrimal_replay_relativeHlawka320Band1BoxCap560272 p (le_of_lt (lt_of_not_ge cut1)) cut2 X (by
          convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
      · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
          (show (13/4 : ℝ)≤(523/160 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut2)) (by norm_num) (by norm_num) hFrame
        exact middlePrimal_replay_relativeHlawka320Band1BoxCap560372 p (le_of_lt (lt_of_not_ge cut2)) cut0 X (by
          convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
  · by_cases cut1 : p≤(263/80 : ℝ)
    · by_cases cut2 : p≤(105/32 : ℝ)
      · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
          (show (13/4 : ℝ)≤(131/40 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut0)) (by norm_num) (by norm_num) hFrame
        exact middlePrimal_replay_relativeHlawka320Band1BoxCap560442 p (le_of_lt (lt_of_not_ge cut0)) cut2 X (by
          convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
      · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
          (show (13/4 : ℝ)≤(105/32 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut2)) (by norm_num) (by norm_num) hFrame
        exact middlePrimal_replay_relativeHlawka320Band1BoxCap560572 p (le_of_lt (lt_of_not_ge cut2)) cut1 X (by
          convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
    · by_cases cut2 : p≤(527/160 : ℝ)
      · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
          (show (13/4 : ℝ)≤(263/80 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut1)) (by norm_num) (by norm_num) hFrame
        exact middlePrimal_replay_relativeHlawka320Band1BoxCap560650 p (le_of_lt (lt_of_not_ge cut1)) cut2 X (by
          convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
      · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
          (show (13/4 : ℝ)≤(527/160 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut2)) (by norm_num) (by norm_num) hFrame
        exact middlePrimal_replay_relativeHlawka320Band1BoxCap560750 p (le_of_lt (lt_of_not_ge cut2)) hhi X (by
          convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails

private theorem cert22 (p : ℝ) (hlo : (13/4 : ℝ)≤p) (hhi : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (affineFrameK (13/4 : ℝ) (118099/100000 : ℝ) (19/5 : ℝ) p) (affineFrameA (13/4 : ℝ) (37761/50000 : ℝ) (11/4 : ℝ) p) (71317/100000 : ℝ) X ![![0,2,1],![1,2,0],![2,1,0]] (fun _ _ => true))
    (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  by_cases cut0 : p≤(131/40 : ℝ)
  · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
      (show (13/4 : ℝ)≤(13/4 : ℝ) by norm_num) hlo (by norm_num) (by norm_num) hFrame
    exact middlePrimal_replay_relativeHlawka320Band1BoxCap560090 p hlo cut0 X (by
      convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
  · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
      (show (13/4 : ℝ)≤(131/40 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut0)) (by norm_num) (by norm_num) hFrame
    exact middlePrimal_replay_relativeHlawka320Band1BoxCap560510 p (le_of_lt (lt_of_not_ge cut0)) hhi X (by
      convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails

private theorem cert23 (p : ℝ) (hlo : (13/4 : ℝ)≤p) (hhi : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (affineFrameK (13/4 : ℝ) (118099/100000 : ℝ) (19/5 : ℝ) p) (affineFrameA (13/4 : ℝ) (37761/50000 : ℝ) (11/4 : ℝ) p) (71317/100000 : ℝ) X ![![0,2,1],![1,2,0],![2,1,0]] (fun _ _ => true))
    (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  by_cases cut0 : p≤(131/40 : ℝ)
  · by_cases cut1 : p≤(261/80 : ℝ)
    · by_cases cut2 : p≤(521/160 : ℝ)
      · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
          (show (13/4 : ℝ)≤(13/4 : ℝ) by norm_num) hlo (by norm_num) (by norm_num) hFrame
        exact middlePrimal_replay_relativeHlawka320Band1BoxCap560030 p hlo cut2 X (by
          convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
      · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
          (show (13/4 : ℝ)≤(521/160 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut2)) (by norm_num) (by norm_num) hFrame
        exact middlePrimal_replay_relativeHlawka320Band1BoxCap560200 p (le_of_lt (lt_of_not_ge cut2)) cut1 X (by
          convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
    · by_cases cut2 : p≤(523/160 : ℝ)
      · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
          (show (13/4 : ℝ)≤(261/80 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut1)) (by norm_num) (by norm_num) hFrame
        exact middlePrimal_replay_relativeHlawka320Band1BoxCap560280 p (le_of_lt (lt_of_not_ge cut1)) cut2 X (by
          convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
      · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
          (show (13/4 : ℝ)≤(523/160 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut2)) (by norm_num) (by norm_num) hFrame
        exact middlePrimal_replay_relativeHlawka320Band1BoxCap560380 p (le_of_lt (lt_of_not_ge cut2)) cut0 X (by
          convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
  · by_cases cut1 : p≤(263/80 : ℝ)
    · by_cases cut2 : p≤(105/32 : ℝ)
      · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
          (show (13/4 : ℝ)≤(131/40 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut0)) (by norm_num) (by norm_num) hFrame
        exact middlePrimal_replay_relativeHlawka320Band1BoxCap560450 p (le_of_lt (lt_of_not_ge cut0)) cut2 X (by
          convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
      · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
          (show (13/4 : ℝ)≤(105/32 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut2)) (by norm_num) (by norm_num) hFrame
        exact middlePrimal_replay_relativeHlawka320Band1BoxCap560580 p (le_of_lt (lt_of_not_ge cut2)) cut1 X (by
          convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
    · by_cases cut2 : p≤(527/160 : ℝ)
      · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
          (show (13/4 : ℝ)≤(263/80 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut1)) (by norm_num) (by norm_num) hFrame
        exact middlePrimal_replay_relativeHlawka320Band1BoxCap560651 p (le_of_lt (lt_of_not_ge cut1)) cut2 X (by
          convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails
      · have hw := orderedChart_affine_at_left (show 1≤(13/4 : ℝ) by norm_num)
          (show (13/4 : ℝ)≤(527/160 : ℝ) by norm_num) (le_of_lt (lt_of_not_ge cut2)) (by norm_num) (by norm_num) hFrame
        exact middlePrimal_replay_relativeHlawka320Band1BoxCap560760 p (le_of_lt (lt_of_not_ge cut2)) hhi X (by
          convert hw using 1 <;> norm_num [affineFrameK,affineFrameA]) hEscape hTails

theorem localizeHlawka320Band1BoxCap56 (p : ℝ) (hlo : (13/4 : ℝ)≤p) (hhi : p≤(33/10 : ℝ))
    (X : Matrix3) (o : Fin 3 → Fin 3 → Fin 3) (h : PositiveOrdered p (affineFrameK (13/4 : ℝ) (118099/100000 : ℝ) (19/5 : ℝ) p) (affineFrameA (13/4 : ℝ) (37761/50000 : ℝ) (11/4 : ℝ) p) (71317/100000 : ℝ) X o) (hTails : SmallPairTails (1/4 : ℝ) X) :
    (-(18/25 : ℝ)*averageOffDiagonal X≤(41/50 : ℝ)*X 0 0 ∧ (41/50 : ℝ)*X 0 0≤ -(21/40 : ℝ)*averageOffDiagonal X) ∧
    ((18/25 : ℝ)*averageOffDiagonal X≤(41/50 : ℝ)*X 0 1 ∧ (41/50 : ℝ)*X 0 1≤(91/100 : ℝ)*averageOffDiagonal X) := by
  obtain ⟨i,hi⟩ := upperFrameOrders_complete h
  fin_cases i
  · have ho : o=![![0,1,2],![1,0,2],![2,0,1]] := hi.symm.trans (by decide +kernel)
    have hChart := h.1
    rw [ho] at hChart
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
    · by_contra! hn
      apply cert0 p hlo hhi X hChart _ hTails
      unfold averageOffDiagonal at hn
      linarith only [hn]
    · by_contra! hn
      apply cert1 p hlo hhi X hChart _ hTails
      unfold averageOffDiagonal at hn
      linarith only [hn]
    · by_contra! hn
      apply cert2 p hlo hhi X hChart _ hTails
      unfold averageOffDiagonal at hn
      linarith only [hn]
    · by_contra! hn
      apply cert3 p hlo hhi X hChart _ hTails
      unfold averageOffDiagonal at hn
      linarith only [hn]
  · have ho : o=![![0,1,2],![1,0,2],![2,1,0]] := hi.symm.trans (by decide +kernel)
    have hChart := h.1
    rw [ho] at hChart
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
    · by_contra! hn
      apply cert4 p hlo hhi X hChart _ hTails
      unfold averageOffDiagonal at hn
      linarith only [hn]
    · by_contra! hn
      apply cert5 p hlo hhi X hChart _ hTails
      unfold averageOffDiagonal at hn
      linarith only [hn]
    · by_contra! hn
      apply cert6 p hlo hhi X hChart _ hTails
      unfold averageOffDiagonal at hn
      linarith only [hn]
    · by_contra! hn
      apply cert7 p hlo hhi X hChart _ hTails
      unfold averageOffDiagonal at hn
      linarith only [hn]
  · have ho : o=![![0,1,2],![1,2,0],![2,0,1]] := hi.symm.trans (by decide +kernel)
    have hChart := h.1
    rw [ho] at hChart
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
    · by_contra! hn
      apply cert8 p hlo hhi X hChart _ hTails
      unfold averageOffDiagonal at hn
      linarith only [hn]
    · by_contra! hn
      apply cert9 p hlo hhi X hChart _ hTails
      unfold averageOffDiagonal at hn
      linarith only [hn]
    · by_contra! hn
      apply cert10 p hlo hhi X hChart _ hTails
      unfold averageOffDiagonal at hn
      linarith only [hn]
    · by_contra! hn
      apply cert11 p hlo hhi X hChart _ hTails
      unfold averageOffDiagonal at hn
      linarith only [hn]
  · have ho : o=![![0,1,2],![1,2,0],![2,1,0]] := hi.symm.trans (by decide +kernel)
    have hChart := h.1
    rw [ho] at hChart
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
    · by_contra! hn
      apply cert12 p hlo hhi X hChart _ hTails
      unfold averageOffDiagonal at hn
      linarith only [hn]
    · by_contra! hn
      apply cert13 p hlo hhi X hChart _ hTails
      unfold averageOffDiagonal at hn
      linarith only [hn]
    · by_contra! hn
      apply cert14 p hlo hhi X hChart _ hTails
      unfold averageOffDiagonal at hn
      linarith only [hn]
    · by_contra! hn
      apply cert15 p hlo hhi X hChart _ hTails
      unfold averageOffDiagonal at hn
      linarith only [hn]
  · have ho : o=![![0,2,1],![1,0,2],![2,0,1]] := hi.symm.trans (by decide +kernel)
    have hChart := h.1
    rw [ho] at hChart
    let e : Equiv.Perm (Fin 3) := Equiv.swap 1 2
    let Y := transform e e (fun _ => true) X
    have hSwap := (positive_chart_conjugate h e).1
    have hOrder : (fun i j => e.symm (o (e i) j))=![![0,1,2],![1,0,2],![2,0,1]] := by rw [ho]; decide +kernel
    rw [hOrder] at hSwap
    have hTailSwap : SmallPairTails (1/4 : ℝ) Y := by
      intro i j hne
      simpa only [Y,pair_transform,signValue,if_true,one_mul] using hTails (e i) (e j) (e.injective.ne hne)
    have he : e 0=0 := by decide +kernel
    have hY : Y 0 0=X 0 0 := by simp only [Y,transform,signValue,if_true,one_mul,he]
    have hAvg : averageOffDiagonal Y=averageOffDiagonal X := averageOffDiagonal_transform e X
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
    · by_contra! hn
      apply cert0 p hlo hhi Y hSwap _ hTailSwap
      change (41/50 : ℝ)*Y 0 0 + (3/25 : ℝ)*(Y 0 1 + Y 0 2 + Y 1 0 + Y 1 2 + Y 2 0 + Y 2 1) ≤ 0
      simp only [hY]
      unfold averageOffDiagonal at hAvg hn
      linarith only [hn,hAvg]
    · by_contra! hn
      apply cert1 p hlo hhi Y hSwap _ hTailSwap
      change (-41/50 : ℝ)*Y 0 0 + (-7/80 : ℝ)*(Y 0 1 + Y 0 2 + Y 1 0 + Y 1 2 + Y 2 0 + Y 2 1) ≤ 0
      simp only [hY]
      unfold averageOffDiagonal at hAvg hn
      linarith only [hn,hAvg]
    · by_contra! hn
      apply cert16 p hlo hhi X hChart _ hTails
      unfold averageOffDiagonal at hn
      linarith only [hn]
    · by_contra! hn
      apply cert17 p hlo hhi X hChart _ hTails
      unfold averageOffDiagonal at hn
      linarith only [hn]
  · have ho : o=![![0,2,1],![1,0,2],![2,1,0]] := hi.symm.trans (by decide +kernel)
    have hChart := h.1
    rw [ho] at hChart
    let e : Equiv.Perm (Fin 3) := Equiv.swap 1 2
    let Y := transform e e (fun _ => true) X
    have hSwap := (positive_chart_conjugate h e).1
    have hOrder : (fun i j => e.symm (o (e i) j))=![![0,1,2],![1,2,0],![2,0,1]] := by rw [ho]; decide +kernel
    rw [hOrder] at hSwap
    have hTailSwap : SmallPairTails (1/4 : ℝ) Y := by
      intro i j hne
      simpa only [Y,pair_transform,signValue,if_true,one_mul] using hTails (e i) (e j) (e.injective.ne hne)
    have he : e 0=0 := by decide +kernel
    have hY : Y 0 0=X 0 0 := by simp only [Y,transform,signValue,if_true,one_mul,he]
    have hAvg : averageOffDiagonal Y=averageOffDiagonal X := averageOffDiagonal_transform e X
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
    · by_contra! hn
      apply cert8 p hlo hhi Y hSwap _ hTailSwap
      change (41/50 : ℝ)*Y 0 0 + (3/25 : ℝ)*(Y 0 1 + Y 0 2 + Y 1 0 + Y 1 2 + Y 2 0 + Y 2 1) ≤ 0
      simp only [hY]
      unfold averageOffDiagonal at hAvg hn
      linarith only [hn,hAvg]
    · by_contra! hn
      apply cert9 p hlo hhi Y hSwap _ hTailSwap
      change (-41/50 : ℝ)*Y 0 0 + (-7/80 : ℝ)*(Y 0 1 + Y 0 2 + Y 1 0 + Y 1 2 + Y 2 0 + Y 2 1) ≤ 0
      simp only [hY]
      unfold averageOffDiagonal at hAvg hn
      linarith only [hn,hAvg]
    · by_contra! hn
      apply cert18 p hlo hhi X hChart _ hTails
      unfold averageOffDiagonal at hn
      linarith only [hn]
    · by_contra! hn
      apply cert19 p hlo hhi X hChart _ hTails
      unfold averageOffDiagonal at hn
      linarith only [hn]
  · have ho : o=![![0,2,1],![1,2,0],![2,0,1]] := hi.symm.trans (by decide +kernel)
    have hChart := h.1
    rw [ho] at hChart
    let e : Equiv.Perm (Fin 3) := Equiv.swap 1 2
    let Y := transform e e (fun _ => true) X
    have hSwap := (positive_chart_conjugate h e).1
    have hOrder : (fun i j => e.symm (o (e i) j))=![![0,1,2],![1,0,2],![2,1,0]] := by rw [ho]; decide +kernel
    rw [hOrder] at hSwap
    have hTailSwap : SmallPairTails (1/4 : ℝ) Y := by
      intro i j hne
      simpa only [Y,pair_transform,signValue,if_true,one_mul] using hTails (e i) (e j) (e.injective.ne hne)
    have he : e 0=0 := by decide +kernel
    have hY : Y 0 0=X 0 0 := by simp only [Y,transform,signValue,if_true,one_mul,he]
    have hAvg : averageOffDiagonal Y=averageOffDiagonal X := averageOffDiagonal_transform e X
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
    · by_contra! hn
      apply cert4 p hlo hhi Y hSwap _ hTailSwap
      change (41/50 : ℝ)*Y 0 0 + (3/25 : ℝ)*(Y 0 1 + Y 0 2 + Y 1 0 + Y 1 2 + Y 2 0 + Y 2 1) ≤ 0
      simp only [hY]
      unfold averageOffDiagonal at hAvg hn
      linarith only [hn,hAvg]
    · by_contra! hn
      apply cert5 p hlo hhi Y hSwap _ hTailSwap
      change (-41/50 : ℝ)*Y 0 0 + (-7/80 : ℝ)*(Y 0 1 + Y 0 2 + Y 1 0 + Y 1 2 + Y 2 0 + Y 2 1) ≤ 0
      simp only [hY]
      unfold averageOffDiagonal at hAvg hn
      linarith only [hn,hAvg]
    · by_contra! hn
      apply cert20 p hlo hhi X hChart _ hTails
      unfold averageOffDiagonal at hn
      linarith only [hn]
    · by_contra! hn
      apply cert21 p hlo hhi X hChart _ hTails
      unfold averageOffDiagonal at hn
      linarith only [hn]
  · have ho : o=![![0,2,1],![1,2,0],![2,1,0]] := hi.symm.trans (by decide +kernel)
    have hChart := h.1
    rw [ho] at hChart
    let e : Equiv.Perm (Fin 3) := Equiv.swap 1 2
    let Y := transform e e (fun _ => true) X
    have hSwap := (positive_chart_conjugate h e).1
    have hOrder : (fun i j => e.symm (o (e i) j))=![![0,1,2],![1,2,0],![2,1,0]] := by rw [ho]; decide +kernel
    rw [hOrder] at hSwap
    have hTailSwap : SmallPairTails (1/4 : ℝ) Y := by
      intro i j hne
      simpa only [Y,pair_transform,signValue,if_true,one_mul] using hTails (e i) (e j) (e.injective.ne hne)
    have he : e 0=0 := by decide +kernel
    have hY : Y 0 0=X 0 0 := by simp only [Y,transform,signValue,if_true,one_mul,he]
    have hAvg : averageOffDiagonal Y=averageOffDiagonal X := averageOffDiagonal_transform e X
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
    · by_contra! hn
      apply cert12 p hlo hhi Y hSwap _ hTailSwap
      change (41/50 : ℝ)*Y 0 0 + (3/25 : ℝ)*(Y 0 1 + Y 0 2 + Y 1 0 + Y 1 2 + Y 2 0 + Y 2 1) ≤ 0
      simp only [hY]
      unfold averageOffDiagonal at hAvg hn
      linarith only [hn,hAvg]
    · by_contra! hn
      apply cert13 p hlo hhi Y hSwap _ hTailSwap
      change (-41/50 : ℝ)*Y 0 0 + (-7/80 : ℝ)*(Y 0 1 + Y 0 2 + Y 1 0 + Y 1 2 + Y 2 0 + Y 2 1) ≤ 0
      simp only [hY]
      unfold averageOffDiagonal at hAvg hn
      linarith only [hn,hAvg]
    · by_contra! hn
      apply cert22 p hlo hhi X hChart _ hTails
      unfold averageOffDiagonal at hn
      linarith only [hn]
    · by_contra! hn
      apply cert23 p hlo hhi X hChart _ hTails
      unfold averageOffDiagonal at hn
      linarith only [hn]


end HlawkaSchatten.MiddlePrimal

theorem solution (p : ℝ) (hlo : (13/4 : ℝ)≤p) (hhi : p≤(33/10 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (o : Fin 3 → Fin 3 → Fin 3)
    (h : OrderedChart p ((118099/100000 : ℝ)+(19/5 : ℝ)*(1/(13/4 : ℝ)-1/p)) (3*((37761/50000 : ℝ)-(11/4 : ℝ)*(1/(13/4 : ℝ)-1/p))) (71317/100000 : ℝ) X o (fun _ _ => true) ∧ ∀ i,o i 0=i)
    (ht : ∀ i j : Fin 3, i≠j → pair X i j≤(1/4 : ℝ)*pair X i i) :
    let a := (X 0 1+X 0 2+X 1 0+X 1 2+X 2 0+X 2 1)/6
    (-(18/25 : ℝ)*a≤(41/50 : ℝ)*X 0 0 ∧ (41/50 : ℝ)*X 0 0≤ -(21/40 : ℝ)*a) ∧ ((18/25 : ℝ)*a≤(41/50 : ℝ)*X 0 1 ∧ (41/50 : ℝ)*X 0 1≤(91/100 : ℝ)*a) := by
  exact localizeHlawka320Band1BoxCap56 p hlo hhi X o h ht

#print axioms solution
