-- Prove2me | solution 1 for SymBreakQGT.lemma_J_44
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-12-14T06:03:52.952369+00:00
-- url     : https://prove2.me/submissions/7f254e25-537f-47f7-9760-351997ddfead

import Mathlib
import Definitions.hex_fc.hex_7d.Def_SymBreakQGT_Basic
import Definitions.hex_fb.hex_c2.Def_SymBreakQGT_SDP
import Definitions.hex_ac.hex_3b.Def_SymBreakQGT_QLAN
import Definitions.hex_85.hex_52.Def_SymBreakQGT_FockTools

open Matrix Filter Asymptotics SymBreakQGT
open scoped ComplexOrder Manifold ContDiff Topology ENNReal

noncomputable section
namespace CoherentTail
variable {M : Type} [Fintype M]

lemma expo (a : M → ℝ) (ha : ∀ i, 0 ≤ a i) :
    HasSum (fun y : M → ℕ => ∏ j, (a j) ^ (y j) / (y j).factorial) (Real.exp (∑ j, a j)) := by
  classical
  let S := fun n => Fintype.piFinset (fun _ : M => Finset.range n)
  let F := fun y : M → ℕ => ∏ j, (a j) ^ (y j) / (y j).factorial
  have ht : Tendsto S atTop atTop := by
    apply tendsto_atTop_finset_of_monotone
    · intro n m h y hy
      exact Fintype.mem_piFinset.mpr fun i => Finset.range_mono h (Fintype.mem_piFinset.mp hy i)
    · intro y
      exact ⟨Finset.univ.sup y + 1, Fintype.mem_piFinset.mpr fun i =>
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := y) (Finset.mem_univ i)))⟩
  have hlim : Tendsto (fun n => ∑ y ∈ S n, F y) atTop (𝓝 (Real.exp (∑ j, a j))) := by
    have he (n : ℕ) : (∑ y ∈ S n, F y) =
        ∏ j, ∑ m ∈ Finset.range n, a j ^ m / (m.factorial : ℝ) :=
      (Finset.prod_univ_sum (κ := fun _ : M => ℕ) (fun _ => Finset.range n)
        (fun j m => a j ^ m / (m.factorial : ℝ))).symm
    rw [Real.exp_sum]
    simp only [he, Real.exp_eq_exp_ℝ]
    exact tendsto_finsetProd _ fun j _ => (NormedSpace.expSeries_div_hasSum_exp (a j)).tendsto_sum_nat
  have hpos (y : M → ℕ) : 0 ≤ F y :=
    Finset.prod_nonneg fun j _ => div_nonneg (pow_nonneg (ha j) _) (Nat.cast_nonneg _)
  have hs : Summable F := by
    apply summable_of_sum_le (c := Real.exp (∑ j, a j)) hpos
    intro s
    apply ge_of_tendsto hlim
    filter_upwards [ht.eventually (eventually_ge_atTop s)] with n hn
    exact Finset.sum_le_sum_of_subset_of_nonneg hn (fun y _ _ => hpos y)
  exact hasSum_of_subseq_of_summable hs.norm ht hlim

lemma moment (x : M → ℂ) (r : ℝ) (hr : 0 ≤ r) :
    HasSum (fun y : M → ℕ => r ^ numTot y * ‖coherentVec x y‖ ^ 2)
      (Real.exp ((r - 1) * ∑ j, ‖x j‖ ^ 2)) := by
  have h := (expo (fun i => r * ‖x i‖ ^ 2) (fun i => by positivity)).mul_left
    (Real.exp (-(∑ j, ‖x j‖ ^ 2)))
  rw [← Real.exp_add, ← Finset.mul_sum, show -(∑ j, ‖x j‖ ^ 2) + r * (∑ j, ‖x j‖ ^ 2) =
    (r - 1) * ∑ j, ‖x j‖ ^ 2 by ring] at h
  refine h.congr_fun fun y => ?_
  rw [coherentVec, norm_mul, mul_pow, Complex.norm_of_nonneg (Real.exp_pos _).le, sq (Real.exp _),
    ← Real.exp_add, add_halves, norm_prod, ← Finset.prod_pow, numTot, ← Finset.prod_pow_eq_pow_sum,
    mul_left_comm, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [norm_div, norm_pow, div_pow, Complex.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (Nat.cast_nonneg _), mul_pow, pow_right_comm, mul_div_assoc]

end CoherentTail
namespace CoherentTail
variable {M : Type} [Fintype M]

lemma scale {η β α : ℝ} (hs : ScaleConditions η β α) :
    ∀ᶠ n : ℕ in atTop, 1 ≤ cutN η n ∧
      3 * (3 * (n : ℝ) ^ betaBar β η) ^ 2 ≤ cutN η n * Real.log 2 := by
  have hy : 0 < η := hs.1
  have hb : 2 * betaBar β η < η := by unfold betaBar; linarith [hs.2.2.2.1]
  have ht : Tendsto (fun n : ℕ => (n : ℝ) ^ (2 * betaBar β η - η)) atTop (𝓝 0) := by
    rw [show 2 * betaBar β η - η = -(η - 2 * betaBar β η) by ring]
    exact (tendsto_rpow_neg_atTop (sub_pos.mpr hb)).comp tendsto_natCast_atTop_atTop
  have hu : Tendsto (fun n : ℕ => (n : ℝ)^η) atTop atTop :=
    (tendsto_rpow_atTop hy).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 216 by norm_num)),
    hu.eventually (eventually_ge_atTop 4), eventually_gt_atTop 0] with n hn he hn'
  have hp : 0 < (n : ℝ) := by exact_mod_cast hn'
  have hf : (n : ℝ) ^ η < (cutL η n : ℝ) + 1 := Nat.lt_floor_add_one _
  have hdiv : cutL η n ≤ 2 * cutN η n + 1 := by unfold cutN; omega
  have hc : (n : ℝ)^η ≤ 4 * cutN η n := by
    have hdiv' : (cutL η n : ℝ) ≤ 2 * cutN η n + 1 := by exact_mod_cast hdiv
    linarith
  constructor
  · exact_mod_cast (show (1 : ℝ) ≤ cutN η n by linarith)
  · rw [Real.rpow_sub hp, div_lt_iff₀ (by positivity), mul_comm (2 : ℝ),
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_mul_natCast hp.le] at hn
    have hl : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    linarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) (cutN η n))]

lemma tail (x : M → ℂ) (m : ℕ) (hm : 3 * (∑ j, ‖x j‖ ^ 2) ≤ m * Real.log 2)
    (f : (M → ℕ) → ℝ) (hf : ∀ y, f y ≤ ‖coherentVec x y‖ ^ 2)
    (hs : ∀ y, numTot y < m → f y = 0) (hsm : Summable f) :
    ∑' y, f y ≤ (2 : ℝ)^(-(m : ℝ)) := by
  have hlim := moment x 4 (by norm_num)
  have hle (y : M → ℕ) : (4 : ℝ)^m * f y ≤ 4 ^ numTot y * ‖coherentVec x y‖ ^ 2 := by
    rcases lt_or_ge (numTot y) m with h|h
    · rw [hs y h, mul_zero]
      positivity
    · exact (mul_le_mul_of_nonneg_left (hf y) (by positivity)).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) h) (sq_nonneg _))
  have hb := (hsm.mul_left ((4 : ℝ)^m)).tsum_le_tsum hle hlim.summable
  rw [hsm.tsum_mul_left, hlim.tsum_eq, show (4 : ℝ) - 1 = 3 by norm_num] at hb
  have hc := (Real.exp_le_exp.mpr hm)
  rw [Real.exp_nat_mul, Real.exp_log (by norm_num)] at hc
  rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, ← one_div, le_div_iff₀ (by positivity)]
  have hd := hb.trans hc
  rw [show (4 : ℝ) = 2*2 by norm_num, mul_pow, mul_assoc] at hd
  exact (mul_le_mul_iff_right₀ (show 0 < (2 : ℝ)^m by positivity)).mp (by
    rwa [mul_one, mul_comm (∑' y, f y)])

lemma estimates (x : M → ℂ) {N : ℕ} (hN : 1 ≤ N)
    (he : 3 * (∑ j, ‖x j‖ ^ 2) ≤ N * Real.log 2) :
    let t : ℝ := ∑' y, if numTot y ≤ N then ‖coherentVec x y‖ ^ 2 else 0
    1 - t ≤ (2 : ℝ) ^ (-(N : ℝ)) ∧
      (∀ m : ℕ, N ≤ m →
        fockNorm (fun y => if numTot y = m then coherentVec x y else 0) ≤ (2 : ℝ) ^ (-(m : ℝ) / 2) ∧
        (2 : ℝ) ^ (-(m : ℝ) / 2) ≤ (2 : ℝ) ^ (-(N : ℝ) / 2)) ∧
      1 / 2 ≤ t := by
  have hsum : HasSum (fun y => ‖coherentVec x y‖ ^ 2) 1 := by
    simpa using moment x 1 (by norm_num)
  intro t
  have hs : Summable (fun y => if numTot y ≤ N then ‖coherentVec x y‖ ^ 2 else 0) :=
    by exact Summable.of_nonneg_of_le (fun _ => by split <;> positivity) (fun _ => by split <;> simp) hsum.summable
  have ht : 1 - t ≤ (2 : ℝ)^(-(N : ℝ)) := by
    have h := tail x N he (fun y => ‖coherentVec x y‖ ^ 2 -
        if numTot y ≤ N then ‖coherentVec x y‖ ^ 2 else 0)
      (fun y => sub_le_self _ (by split <;> positivity))
      (fun y hy => by rw [if_pos hy.le, sub_self]) (hsum.summable.sub hs)
    rwa [hsum.summable.tsum_sub hs, hsum.tsum_eq] at h
  refine ⟨ht, ?_, ?_⟩
  · intro m hm
    have he' := he.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) (by positivity))
    refine ⟨?_, Real.rpow_le_rpow_of_exponent_le (by norm_num) (by gcongr)⟩
    rw [fockNorm, Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [← Real.rpow_mul_natCast (by norm_num)]
    simp only [apply_ite norm, norm_zero, ite_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    push_cast
    rw [div_mul_cancel₀ _ (by norm_num)]
    exact tail x m he' _ (fun y => by split <;> simp)
      (fun y hy => if_neg hy.ne) (by exact Summable.of_nonneg_of_le (fun _ => by split <;> positivity) (fun _ => by split <;> simp) hsum.summable)
  · have hp : (2 : ℝ)^(-(N : ℝ)) ≤ (2 : ℝ)^(-(1 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by simpa using hN)
    rw [Real.rpow_neg (by norm_num) 1, Real.rpow_one] at hp
    linarith

end CoherentTail
theorem solution {d : Type} [Fintype d] [DecidableEq d]
    (ρ₀ : Matrix d d ℂ) (hρ₀ : IsState ρ₀) (μ : d → ℝ)
    (e : OrthonormalBasis d ℂ (EuclideanSpace ℂ d)) (he : IsEigenDecomp ρ₀ μ e)
    (η β α : ℝ) (hsc : ScaleConditions η β α) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ x : JMode μ → ℂ, khorNorm x ≤ 3 * (n : ℝ) ^ betaBar β η →
      let tX : ℝ := ∑' y, if numTot y ≤ cutN η n then ‖coherentVec x y‖ ^ 2 else 0
      1 - tX ≤ (2 : ℝ) ^ (-(cutN η n : ℝ)) ∧
      (∀ m : ℕ, cutN η n ≤ m →
        fockNorm (fun y => if numTot y = m then coherentVec x y else 0) ≤ (2 : ℝ) ^ (-(m : ℝ) / 2) ∧
        (2 : ℝ) ^ (-(m : ℝ) / 2) ≤ (2 : ℝ) ^ (-(cutN η n : ℝ) / 2)) ∧
      1 / 2 ≤ tX := by
  -- The bound works on any finite mode space, independently of its spectral origin.
  have _ := hρ₀
  have _ := he
  filter_upwards [CoherentTail.scale hsc] with n hn
  intro x hx
  refine CoherentTail.estimates x hn.1 (le_trans ?_ hn.2)
  have hp := pow_le_pow_left₀ (Real.sqrt_nonneg _) hx 2
  rw [Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))] at hp
  exact mul_le_mul_of_nonneg_left hp (by norm_num)
