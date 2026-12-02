-- Prove2me | solution 1 for RandLatEnum.eq_4_5
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T03:36:59.462462+00:00
-- url     : https://prove2.me/submissions/ccbf3fe9-dfb9-435e-b050-80741e9340cc

import Mathlib
import Definitions.hex_49.hex_e5.Def_KannanLattice_Core_Lattice
import Definitions.hex_21.hex_5f.Def_RandLatEnum_prefixLogDet
import Definitions.hex_9b.hex_19.Def_RandLatEnum_dualBasis
import Definitions.hex_6d.hex_79.Def_RandLatEnum_revBasis
import Definitions.hex_dd.hex_07.Def_KannanLattice_Core_IsReduced
import Definitions.hex_b0.hex_c4.Def_RandLatEnum_pH
import Definitions.hex_92.hex_56.Def_RandLatEnum_pD
import Theorems.hex_7e.hex_dc.Thm_RandLatEnum_lemma_4_1

section
namespace RandLatEnum.Dev.E45

open KannanLattice.Core InnerProductSpace

variable {d k : ℕ}

theorem inner_zero_of_span {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : E) {s : Set E} (h : ∀ x ∈ s, inner ℝ v x = 0) :
    ∀ x ∈ Submodule.span ℝ s, inner ℝ v x = 0 := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => simp
  | add x y _ _ hx hy => rw [inner_add_right, hx, hy, add_zero]
  | smul a x _ hx => rw [inner_smul_right, hx, mul_zero]

theorem dual_inner (b : Fin d → EuclideanSpace ℝ (Fin k)) (hb : LinearIndependent ℝ b)
    (i j : Fin d) :
    inner ℝ (RandLatEnum.dualBasis b i) (b j) = if i = j then 1 else 0 := by
  have hdet : (Matrix.of fun p q : Fin d => inner ℝ (b p) (b q)).det ≠ 0 :=
    Matrix.det_gram_ne_zero_iff_linearIndependent.mpr hb
  have hu : IsUnit (Matrix.of fun p q : Fin d => inner ℝ (b p) (b q)).det := isUnit_iff_ne_zero.mpr hdet
  have h := congrFun (congrFun (Matrix.nonsing_inv_mul _ hu) i) j
  simp only [RandLatEnum.dualBasis, sum_inner, real_inner_smul_left]
  rw [Matrix.mul_apply] at h
  simpa [Matrix.one_apply] using h

theorem dual_mem_span (b : Fin d → EuclideanSpace ℝ (Fin k)) (i : Fin d) :
    RandLatEnum.dualBasis b i ∈ Submodule.span ℝ (Set.range b) :=
  Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

theorem expand (b : Fin d → EuclideanSpace ℝ (Fin k)) (hb : LinearIndependent ℝ b)
    (x : EuclideanSpace ℝ (Fin k)) (hx : x ∈ Submodule.span ℝ (Set.range b)) :
    x = ∑ t, inner ℝ x (b t) • RandLatEnum.dualBasis b t := by
  set y := (∑ t, inner ℝ x (b t) • RandLatEnum.dualBasis b t) - x with hy
  have hymem : y ∈ Submodule.span ℝ (Set.range b) :=
    Submodule.sub_mem _ (Submodule.sum_mem _ fun t _ =>
      Submodule.smul_mem _ _ (dual_mem_span b t)) hx
  have hyb : ∀ s, inner ℝ y (b s) = 0 := by
    intro s
    rw [hy, inner_sub_left, sum_inner]
    simp only [real_inner_smul_left, dual_inner b hb]
    simp
  have h0 : ∀ z ∈ Submodule.span ℝ (Set.range b), inner ℝ y z = 0 := by
    apply inner_zero_of_span
    rintro _ ⟨s, rfl⟩
    exact hyb s
  have := h0 y hymem
  rw [real_inner_self_eq_norm_sq] at this
  have : y = 0 := by simpa using this
  exact (sub_eq_zero.mp this).symm

theorem lin_indep_dual (b : Fin d → EuclideanSpace ℝ (Fin k)) (hb : LinearIndependent ℝ b) :
    LinearIndependent ℝ (RandLatEnum.dualBasis b) := by
  rw [Fintype.linearIndependent_iff]
  intro a ha j
  have := congrArg (fun v => inner ℝ v (b j)) ha
  simp only [sum_inner, real_inner_smul_left, dual_inner b hb, inner_zero_left] at this
  simpa using this

theorem lin_indep_rev_dual (b : Fin d → EuclideanSpace ℝ (Fin k)) (hb : LinearIndependent ℝ b) :
    LinearIndependent ℝ (RandLatEnum.revBasis (RandLatEnum.dualBasis b)) :=
  (lin_indep_dual b hb).comp Fin.rev Fin.rev_injective

theorem gs_rev (b : Fin d → EuclideanSpace ℝ (Fin k)) (hb : LinearIndependent ℝ b) (m : Fin d) :
    gramSchmidt ℝ (RandLatEnum.revBasis (RandLatEnum.dualBasis b)) (Fin.rev m) =
      (‖gramSchmidt ℝ b m‖ ^ 2)⁻¹ • gramSchmidt ℝ b m := by
  set c' := RandLatEnum.revBasis (RandLatEnum.dualBasis b) with hc'
  set g := gramSchmidt ℝ b m with hg
  have hg0 : g ≠ 0 := gramSchmidt_ne_zero m hb
  have hgn : ‖g‖ ^ 2 ≠ 0 := by positivity
  set v := (‖g‖ ^ 2)⁻¹ • g with hv
  set S := Submodule.span ℝ (c' '' Set.Iio (Fin.rev m)) with hS
  have hc'def : ∀ j, c' j = RandLatEnum.dualBasis b (Fin.rev j) := fun j => rfl
  -- inner products of g with b
  have hgb_lt : ∀ s, s < m → inner ℝ g (b s) = 0 := by
    intro s hs
    have hmem : b s ∈ Submodule.span ℝ (gramSchmidt ℝ b '' Set.Iio m) :=
      Submodule.span_mono (Set.image_mono (Set.Iic_subset_Iio.2 hs))
        (mem_span_gramSchmidt ℝ b le_rfl)
    refine inner_zero_of_span g ?_ _ hmem
    rintro _ ⟨r, hr, rfl⟩
    exact gramSchmidt_orthogonal ℝ b (ne_of_gt hr)
  have hgb_eq : inner ℝ g (b m) = ‖g‖ ^ 2 := by
    have h := gramSchmidt_def'' ℝ b m
    have h2 : inner ℝ g (b m) = inner ℝ g g + ∑ i ∈ Finset.Iio m,
        (inner ℝ (gramSchmidt ℝ b i) (b m) / ‖gramSchmidt ℝ b i‖ ^ 2) * inner ℝ g (gramSchmidt ℝ b i) := by
      conv_lhs => rw [h]
      rw [inner_add_right, inner_sum]
      simp only [inner_smul_right]
      simp [hg]
    rw [h2, real_inner_self_eq_norm_sq]
    rw [Finset.sum_eq_zero, add_zero]
    intro i hi
    rw [show inner ℝ g (gramSchmidt ℝ b i) = 0 from
      gramSchmidt_orthogonal ℝ b (ne_of_gt (Finset.mem_Iio.1 hi)), mul_zero]
  -- v orthogonal to S
  have hv_orth : ∀ x ∈ S, inner ℝ v x = 0 := by
    apply inner_zero_of_span
    rintro _ ⟨j, hj, rfl⟩
    have hmt : m < Fin.rev j := by
      have := Fin.rev_lt_rev.2 (show j < Fin.rev m from hj)
      simpa using this
    have hgmem : g ∈ Submodule.span ℝ (b '' Set.Iic m) := gramSchmidt_mem_span ℝ b le_rfl
    have : inner ℝ (RandLatEnum.dualBasis b (Fin.rev j)) g = 0 := by
      refine inner_zero_of_span _ ?_ _ hgmem
      rintro _ ⟨s, hs, rfl⟩
      rw [dual_inner b hb]
      have : Fin.rev j ≠ s := ne_of_gt (lt_of_le_of_lt hs hmt)
      simp [this]
    rw [hv, inner_smul_left, hc'def, real_inner_comm, this]
    simp
  -- gs c' orthogonal to S
  have hS' : S = Submodule.span ℝ (gramSchmidt ℝ c' '' Set.Iio (Fin.rev m)) :=
    (span_gramSchmidt_Iio ℝ c' _).symm
  have hgs_orth : ∀ x ∈ S, inner ℝ (gramSchmidt ℝ c' (Fin.rev m)) x = 0 := by
    rw [hS']
    apply inner_zero_of_span
    rintro _ ⟨j, hj, rfl⟩
    exact gramSchmidt_orthogonal ℝ c' (ne_of_gt hj)
  have hd1 : c' (Fin.rev m) - gramSchmidt ℝ c' (Fin.rev m) ∈ S := by
    have h := gramSchmidt_def'' ℝ c' (Fin.rev m)
    have : c' (Fin.rev m) - gramSchmidt ℝ c' (Fin.rev m) = ∑ i ∈ Finset.Iio (Fin.rev m),
        (inner ℝ (gramSchmidt ℝ c' i) (c' (Fin.rev m)) / ‖gramSchmidt ℝ c' i‖ ^ 2) •
          gramSchmidt ℝ c' i := by
      conv_lhs => rw [h]
      simp
    rw [this, hS']
    exact Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨i, Finset.mem_Iio.1 hi, rfl⟩)
  have hd2 : c' (Fin.rev m) - v ∈ S := by
    set u := RandLatEnum.dualBasis b m - v with hu
    have hgmem : g ∈ Submodule.span ℝ (Set.range b) :=
      Submodule.span_mono (by rintro _ ⟨s, _, rfl⟩; exact ⟨s, rfl⟩) (gramSchmidt_mem_span ℝ b (le_refl m))
    have humem : u ∈ Submodule.span ℝ (Set.range b) :=
      Submodule.sub_mem _ (dual_mem_span b m) (Submodule.smul_mem _ _ hgmem)
    have hub : ∀ s, s ≤ m → inner ℝ u (b s) = 0 := by
      intro s hs
      rw [hu, inner_sub_left, dual_inner b hb, hv, real_inner_smul_left]
      rcases hs.lt_or_eq with h | h
      · rw [hgb_lt s h]; simp [ne_of_gt h]
      · subst h
        rw [hgb_eq]; simp [hgn]
    have hexp := expand b hb u humem
    have : c' (Fin.rev m) - v = u := by simp [hc', RandLatEnum.revBasis, hu]
    rw [this, hexp]
    refine Submodule.sum_mem _ fun t _ => ?_
    by_cases ht : t ≤ m
    · rw [hub t ht]; simp
    · rw [not_le] at ht
      refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨Fin.rev t, ?_, ?_⟩)
      · exact Set.mem_Iio.2 (Fin.rev_lt_rev.2 ht)
      · simp [hc', RandLatEnum.revBasis]
  have hw : gramSchmidt ℝ c' (Fin.rev m) - v ∈ S := by
    have := Submodule.sub_mem _ hd2 hd1
    simpa using this
  have h0 : inner ℝ (gramSchmidt ℝ c' (Fin.rev m) - v) (gramSchmidt ℝ c' (Fin.rev m) - v) = 0 := by
    rw [inner_sub_left, hgs_orth _ hw, hv_orth _ hw]; simp
  rw [real_inner_self_eq_norm_sq] at h0
  have : gramSchmidt ℝ c' (Fin.rev m) - v = 0 := by simpa using h0
  exact sub_eq_zero.mp this

theorem gsLen_rev_dual (b : Fin d → EuclideanSpace ℝ (Fin k)) (hb : LinearIndependent ℝ b)
    (i : Fin d) :
    gsLen (RandLatEnum.revBasis (RandLatEnum.dualBasis b)) i = (gsLen b (Fin.rev i))⁻¹ := by
  have h := gs_rev b hb (Fin.rev i)
  rw [Fin.rev_rev] at h
  unfold gsLen
  rw [h, norm_smul]
  have hg0 : ‖gramSchmidt ℝ b (Fin.rev i)‖ ≠ 0 := by
    simpa using gramSchmidt_ne_zero (Fin.rev i) hb
  rw [norm_inv, norm_pow, norm_norm]
  field_simp

theorem gsLen_pos (b : Fin d → EuclideanSpace ℝ (Fin k)) (hb : LinearIndependent ℝ b) (i : Fin d) :
    0 < gsLen b i := by
  unfold gsLen
  exact norm_pos_iff.2 (gramSchmidt_ne_zero i hb)

theorem det_rev_dual (b : Fin d → EuclideanSpace ℝ (Fin k)) (hb : LinearIndependent ℝ b)
    (hdet : latticeDet b = 1) :
    latticeDet (RandLatEnum.revBasis (RandLatEnum.dualBasis b)) = 1 := by
  unfold latticeDet at *
  simp_rw [gsLen_rev_dual b hb]
  rw [Finset.prod_inv_distrib]
  rw [Fintype.prod_equiv Fin.revPerm (fun i => gsLen b (Fin.rev i)) (fun i => gsLen b i)
    (fun i => rfl)] 
  rw [hdet]; simp

theorem dual_prefix (d k : ℕ) (b : Fin d → EuclideanSpace ℝ (Fin k)) (hb : LinearIndependent ℝ b)
    (hdet : KannanLattice.Core.latticeDet b = 1) (j : ℕ) (hj : j ≤ d) :
    RandLatEnum.prefixLogDet b j =
      RandLatEnum.prefixLogDet (RandLatEnum.revBasis (RandLatEnum.dualBasis b)) (d - j) := by
  unfold RandLatEnum.prefixLogDet
  simp_rw [gsLen_rev_dual b hb, Real.log_inv]
  rw [Finset.sum_filter, Finset.sum_filter]
  have hperm : ∑ i : Fin d, (if (i : ℕ) < d - j then -Real.log (gsLen b (Fin.rev i)) else 0) =
      ∑ l : Fin d, (if ¬ ((l : ℕ) < j) then -Real.log (gsLen b l) else 0) := by
    refine Fintype.sum_equiv Fin.revPerm _ _ fun i => ?_
    have : ((i : ℕ) < d - j) ↔ ¬ (((Fin.revPerm i : Fin d) : ℕ) < j) := by
      simp only [Fin.revPerm_apply, Fin.val_rev]
      have := i.2
      omega
    simp only [Fin.revPerm_apply] at this ⊢
    by_cases h : (i : ℕ) < d - j
    · rw [if_pos h, if_pos (this.1 h)]
    · rw [if_neg h, if_neg (fun h' => h (this.2 h'))]
  rw [hperm]
  have htot : ∑ l : Fin d, Real.log (gsLen b l) = 0 := by
    rw [← Real.log_prod (fun l _ => (gsLen_pos b hb l).ne')]
    have : ∏ l : Fin d, gsLen b l = 1 := hdet
    rw [this, Real.log_one]
  have hsplit : ∑ l : Fin d, Real.log (gsLen b l) =
      ∑ l : Fin d, (if (l : ℕ) < j then Real.log (gsLen b l) else 0) +
      ∑ l : Fin d, (if ¬ ((l : ℕ) < j) then Real.log (gsLen b l) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases h : (l : ℕ) < j <;> simp [h]
  have hneg : ∑ l : Fin d, (if ¬ ((l : ℕ) < j) then -Real.log (gsLen b l) else 0) =
      -∑ l : Fin d, (if ¬ ((l : ℕ) < j) then Real.log (gsLen b l) else 0) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases h : (l : ℕ) < j <;> simp [h]
  rw [hneg]
  linarith

end RandLatEnum.Dev.E45

end

section
namespace RandLatEnum.Dev.E45b

lemma pH_unif (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, dist s t < δ → pH s < pH t + ε := by
  have hc : Continuous pH := by
    have : Continuous fun t : ℝ => -(1 / 2) * ((1 - t) * Real.log (1 - t)) :=
      continuous_const.mul (Real.continuous_mul_log.comp (continuous_const.sub continuous_id))
    convert this using 1
    ext t; unfold pH; ring
  have hu := (isCompact_Icc (a := (0:ℝ)) (b := 1)).uniformContinuousOn_of_continuous hc.continuousOn
  rw [Metric.uniformContinuousOn_iff] at hu
  obtain ⟨δ, hδ, h⟩ := hu ε hε
  refine ⟨δ, hδ, fun s hs t ht hst => ?_⟩
  have := h s hs t ht hst
  rw [Real.dist_eq] at this
  have := (abs_lt.1 this).2
  linarith

end RandLatEnum.Dev.E45b

namespace RandLatEnum

open KannanLattice.Core

theorem chk_eq_4_5 :
    (∀ (d k : ℕ) (b : Fin d → EuclideanSpace ℝ (Fin k)),
      LinearIndependent ℝ b → latticeDet b = 1 →
      ∀ j : ℕ, j ≤ d → prefixLogDet b j = prefixLogDet (revBasis (dualBasis b)) (d - j)) ∧
    ∀ ε : ℝ, 0 < ε → ∃ D : ℕ, ∀ d : ℕ, D ≤ d → ∀ (k : ℕ) (b : Fin d → EuclideanSpace ℝ (Fin k)),
      LinearIndependent ℝ b → latticeDet b = 1 → IsReduced (revBasis (dualBasis b)) →
      ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
        prefixLogDet b ⌊t * d⌋₊ / (d * Real.log d) ≤ pD t + ε := by
  refine ⟨fun d k b hb hdet j hj => Dev.E45.dual_prefix d k b hb hdet j hj, ?_⟩
  intro ε hε
  obtain ⟨δ, hδ, hu⟩ := Dev.E45b.pH_unif (ε / 2) (by linarith)
  obtain ⟨D0, hD0⟩ := RandLatEnum.lemma_4_1 (ε / 2) (by linarith)
  refine ⟨max D0 (⌈1 / δ⌉₊ + 1), fun d hd k b hb hdet hred t ht0 ht1 => ?_⟩
  have hdD0 : D0 ≤ d := le_trans (le_max_left _ _) hd
  have hd1 : ⌈1 / δ⌉₊ + 1 ≤ d := le_trans (le_max_right _ _) hd
  have hdpos : (0 : ℝ) < d := by
    have : 1 ≤ d := by omega
    exact_mod_cast this
  set n := ⌊t * d⌋₊ with hn
  have hnd : n ≤ d := by
    have : t * d ≤ d := by nlinarith
    exact Nat.floor_le_of_le this
  have hn1 : (n : ℝ) ≤ t * d := Nat.floor_le (by positivity)
  have hn2 : t * d < n + 1 := Nat.lt_floor_add_one _
  have hd1' : 1 / δ < d := by
    have := Nat.le_ceil (1 / δ)
    have : ((⌈1 / δ⌉₊ + 1 : ℕ) : ℝ) ≤ d := by exact_mod_cast hd1
    push_cast at this
    linarith [Nat.le_ceil (1 / δ)]
  set t' : ℝ := ((d - n : ℕ) : ℝ) / d with ht'
  have hnc : ((d - n : ℕ) : ℝ) = d - n := by rw [Nat.cast_sub hnd]
  have ht'1 : t' = 1 - n / d := by rw [ht', hnc]; field_simp
  have ht'0 : 0 ≤ t' := by rw [ht']; positivity
  have ht'le : t' ≤ 1 := by
    rw [ht'1]; have : (0 : ℝ) ≤ n / d := by positivity
    linarith
  have hfl : ⌊t' * d⌋₊ = d - n := by
    have : t' * d = ((d - n : ℕ) : ℝ) := by rw [ht']; field_simp
    rw [this, Nat.floor_natCast]
  have hdist : dist t' (1 - t) < δ := by
    rw [Real.dist_eq, ht'1]
    have h1 : (n : ℝ) / d ≤ t := by rw [div_le_iff₀ hdpos]; exact hn1
    have h2 : t < ((n : ℝ) + 1) / d := by rw [lt_div_iff₀ hdpos]; exact hn2
    have h3 : 1 / (d : ℝ) < δ := by
      rw [div_lt_iff₀ hdpos]
      have := (div_lt_iff₀ hδ).1 (show 1 / δ < d from hd1')
      linarith
    have e : ((n : ℝ) + 1) / d = n / d + 1 / d := by ring
    rw [abs_lt]
    constructor <;> linarith
  have hpu := hu t' ⟨ht'0, ht'le⟩ (1 - t) ⟨by linarith, by linarith⟩ hdist
  have hL := hD0 d hdD0 k (revBasis (dualBasis b)) (Dev.E45.lin_indep_rev_dual b hb)
    (Dev.E45.det_rev_dual b hb hdet) hred t' ht'0 ht'le
  rw [hfl] at hL
  have hP := Dev.E45.dual_prefix d k b hb hdet n hnd
  rw [hP]
  have : pD t = pH (1 - t) := rfl
  rw [this]
  linarith

end RandLatEnum
end

theorem solution : type_of% @RandLatEnum.chk_eq_4_5 := @RandLatEnum.chk_eq_4_5
