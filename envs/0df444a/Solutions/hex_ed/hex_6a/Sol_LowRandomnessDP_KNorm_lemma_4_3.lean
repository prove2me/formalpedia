-- Prove2me | solution 1 for LowRandomnessDP.KNorm.lemma_4_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T05:57:52.816738+00:00
-- url     : https://prove2.me/submissions/5f0ddcbb-3c77-4197-ae1c-ccb780120613

import Theorems.hex_24.hex_d8.Thm_LowRandomnessDP_KNorm_lemma_3_9
import Theorems.hex_71.hex_6d.Thm_LowRandomnessDP_KNorm_Aux_kNorm_basic

open MeasureTheory
open scoped ENNReal

set_option autoImplicit false

namespace LRDP_PRV

open LowRandomnessDP.KNorm

theorem gibbs_prob {ι O : Type} [MeasurableSpace O] (ε : ℝ) (s : ι → ℝ) (out : ι → O)
    (h : Normalizable ε s) : IsProbabilityMeasure (gibbsMeasure ε s out) := by
  constructor
  unfold gibbsMeasure
  rw [Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  unfold gibbsMass
  simp only [div_eq_mul_inv]
  rw [ENNReal.tsum_mul_right]
  exact ENNReal.mul_inv_cancel h.1.ne' h.2.ne

theorem weight_le {ι : Type} (ε : ℝ) (hε : 0 < ε) (s t : ι → ℝ) (i : ι)
    (h : |s i - t i| ≤ 1) :
    gibbsWeight ε s i ≤ ENNReal.ofReal (Real.exp (ε / 2)) * gibbsWeight ε t i := by
  unfold gibbsWeight
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  have h1 := (abs_le.mp h).1
  nlinarith

theorem mass_le {ι : Type} (ε : ℝ) (hε : 0 < ε) (s t : ι → ℝ)
    (hs : Normalizable ε s) (ht : Normalizable ε t)
    (h : ∀ i, |s i - t i| ≤ 1) (i : ι) :
    gibbsMass ε s i ≤ ENNReal.ofReal (Real.exp ε) * gibbsMass ε t i := by
  set a := ENNReal.ofReal (Real.exp (ε / 2)) with ha
  have hZ : normalizer ε t ≤ a * normalizer ε s := by
    unfold normalizer
    rw [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum (fun j => weight_le ε hε t s j ?_)
    rw [abs_sub_comm]; exact h j
  have hw := weight_le ε hε s t i (h i)
  have haa : ENNReal.ofReal (Real.exp ε) = a * a := by
    rw [ha, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; congr 2; ring
  rw [haa]
  unfold gibbsMass
  rw [ENNReal.div_le_iff hs.1.ne' hs.2.ne]
  calc gibbsWeight ε s i ≤ a * gibbsWeight ε t i := hw
    _ = a * (gibbsWeight ε t i / normalizer ε t * normalizer ε t) := by
        rw [ENNReal.div_mul_cancel ht.1.ne' ht.2.ne]
    _ ≤ a * (gibbsWeight ε t i / normalizer ε t * (a * normalizer ε s)) := by gcongr
    _ = a * a * (gibbsWeight ε t i / normalizer ε t) * normalizer ε s := by ring

theorem gibbs_dp {ι O : Type} [MeasurableSpace O] (ε : ℝ) (hε : 0 < ε) (s t : ι → ℝ)
    (out : ι → O) (hs : Normalizable ε s) (ht : Normalizable ε t)
    (h : ∀ i, |s i - t i| ≤ 1) (E : Set O) (hE : MeasurableSet E) :
    gibbsMeasure ε s out E ≤ ENNReal.ofReal (Real.exp ε) * gibbsMeasure ε t out E := by
  unfold gibbsMeasure
  rw [Measure.sum_apply _ hE, Measure.sum_apply _ hE, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum (fun i => ?_)
  simp only [Measure.smul_apply, smul_eq_mul]
  rw [← mul_assoc]
  gcongr
  exact mass_le ε hε s t hs ht h i

end LRDP_PRV

namespace LRDP_PRV

open LowRandomnessDP.KNorm

theorem cd_bdd {d : ℕ} (K : Set (Vec d)) (hK : IsBody K) (P : CellPartition d)
    (c : P.Cell) (v : Vec d) : BddBelow ((fun x => kNorm K (v - x)) '' c.val) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨x, _, rfl⟩
  exact (LowRandomnessDP.KNorm.Aux.kNorm_basic K hK).1 _

theorem cd_le {d : ℕ} (K : Set (Vec d)) (hK : IsBody K) (P : CellPartition d)
    (c : P.Cell) (v x : Vec d) (hx : x ∈ c.val) : cellDistance K P c v ≤ kNorm K (v - x) :=
  csInf_le (cd_bdd K hK P c v) (Set.mem_image_of_mem _ hx)

theorem cd_nonneg {d : ℕ} (K : Set (Vec d)) (hK : IsBody K) (P : CellPartition d)
    (c : P.Cell) (v : Vec d) : 0 ≤ cellDistance K P c v := by
  obtain ⟨x, hx⟩ := P.nonempty c.val c.2
  apply le_csInf ⟨_, Set.mem_image_of_mem _ hx⟩
  rintro _ ⟨y, _, rfl⟩
  exact (LowRandomnessDP.KNorm.Aux.kNorm_basic K hK).1 _

theorem cd_lip {d : ℕ} (K : Set (Vec d)) (hK : IsBody K) (P : CellPartition d)
    (c : P.Cell) (v w : Vec d) :
    cellDistance K P c v ≤ kNorm K (v - w) + cellDistance K P c w := by
  obtain ⟨x, hx⟩ := P.nonempty c.val c.2
  have key : cellDistance K P c v - kNorm K (v - w) ≤ cellDistance K P c w := by
    apply le_csInf ⟨_, Set.mem_image_of_mem _ hx⟩
    rintro _ ⟨z, hz, rfl⟩
    have h1 := cd_le K hK P c v z hz
    have h2 := (LowRandomnessDP.KNorm.Aux.kNorm_basic K hK).2.1 (v - w) (w - z)
    have h3 : v - w + (w - z) = v - z := by abel
    rw [h3] at h2
    dsimp only
    linarith
  linarith

theorem cd_zero {d : ℕ} (K : Set (Vec d)) (hK : IsBody K) (P : CellPartition d)
    (c : P.Cell) (v : Vec d) (hv : v ∈ c.val) : cellDistance K P c v = 0 := by
  apply le_antisymm _ (cd_nonneg K hK P c v)
  have := cd_le K hK P c v v hv
  simpa [kNorm, gauge_zero] using this

theorem tsum_indicator_le {ι : Type} (S : Set ι) (b : ℝ) (h : CountLe S b) :
    ∑' c, S.indicator (fun _ => (1 : ℝ≥0∞)) c ≤ ENNReal.ofReal b := by
  classical
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le (fun t => ?_)
  have h1 : ∑ c ∈ t, S.indicator (fun _ => (1 : ℝ≥0∞)) c = ((t.filter (· ∈ S)).card : ℝ≥0∞) := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    simp [Set.indicator_apply]
  rw [h1, ← ENNReal.ofReal_natCast]
  apply ENNReal.ofReal_le_ofReal
  apply h
  intro i hi
  exact (Finset.mem_filter.mp hi).2

theorem summable_aux (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) (d : ℕ) :
    Summable (fun j : ℕ => ((j : ℝ) + 1) ^ d * r ^ j) := by
  have hg := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) d
    (show ‖r‖ < 1 by rw [Real.norm_of_nonneg hr0.le]; exact hr1)
  have h2 := ((summable_nat_add_iff 1).mpr hg).mul_left r⁻¹
  refine h2.congr (fun j => ?_)
  push_cast
  rw [pow_succ]
  field_simp

theorem normalizable {d : ℕ} (K : Set (Vec d)) (hK : IsBody K)
    (P : CellPartition d) (k : ℕ → ℕ) (ρ : ℝ) (hP : IsMSSP K P k ρ)
    (ε : ℝ) (hε : 0 < ε) (v : Vec d) :
    Normalizable ε (fun c => cellDistance K P c v) := by
  have hρ : 0 < ρ := hP.2.1
  constructor
  · obtain ⟨c, ⟨hc, hv⟩, _⟩ := P.covers_uniquely v
    have h1 : gibbsWeight ε (fun c => cellDistance K P c v) ⟨c, hc⟩ = 1 := by
      show ENNReal.ofReal (Real.exp (-(ε / 2) * cellDistance K P ⟨c, hc⟩ v)) = 1
      rw [cd_zero K hK P ⟨c, hc⟩ v hv]
      simp
    unfold normalizer
    calc (0 : ℝ≥0∞) < 1 := one_pos
      _ = _ := h1.symm
      _ ≤ _ := ENNReal.le_tsum _
  · set r : ℝ := Real.exp (-(ε / 2) * ρ) with hr
    have hr0 : 0 < r := Real.exp_pos _
    have hr1 : r < 1 := by
      rw [hr, Real.exp_lt_one_iff]
      have : 0 < ε / 2 * ρ := by positivity
      linarith
    let N : ℕ → Set P.Cell := fun j => nearCells K P ρ ((j : ℝ) + 1) v
    let b : ℕ → ℝ := fun j => (k 1 : ℝ) * (3 * ((j : ℝ) + 1)) ^ d
    have hstep : ∀ c : P.Cell, gibbsWeight ε (fun c => cellDistance K P c v) c ≤
        ∑' j, ENNReal.ofReal (r ^ j) * (N j).indicator (fun _ => (1 : ℝ≥0∞)) c := by
      intro c
      set Δ := cellDistance K P c v with hΔ
      have hΔ0 : 0 ≤ Δ := cd_nonneg K hK P c v
      set j0 := ⌊Δ / ρ⌋₊ with hj0
      refine le_trans ?_ (ENNReal.le_tsum j0)
      have hmem : c ∈ N j0 := by
        show cellDistance K P c v < ((j0 : ℝ) + 1) * ρ
        have := Nat.lt_floor_add_one (Δ / ρ)
        rw [div_lt_iff₀ hρ] at this
        exact this
      rw [Set.indicator_of_mem hmem, mul_one]
      unfold gibbsWeight
      apply ENNReal.ofReal_le_ofReal
      rw [hr, ← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      have h1 : (j0 : ℝ) ≤ Δ / ρ := Nat.floor_le (div_nonneg hΔ0 hρ.le)
      have h2 : (j0 : ℝ) * ρ ≤ Δ := by rwa [le_div_iff₀ hρ] at h1
      dsimp only
      nlinarith
    have hsum : normalizer ε (fun c => cellDistance K P c v) ≤
        ∑' j, ENNReal.ofReal (r ^ j * b j) := by
      unfold normalizer
      refine le_trans (ENNReal.tsum_le_tsum hstep) ?_
      rw [ENNReal.tsum_comm]
      refine ENNReal.tsum_le_tsum (fun j => ?_)
      rw [ENNReal.tsum_mul_left, ENNReal.ofReal_mul (by positivity)]
      gcongr
      exact tsum_indicator_le _ _ (lemma_3_9 K hK P k ρ hP v ((j : ℝ) + 1)
        (by have : (0 : ℝ) ≤ j := Nat.cast_nonneg j; linarith))
    have hsumm : Summable (fun j : ℕ => r ^ j * b j) := by
      have := (summable_aux r hr0 hr1 d).mul_left ((k 1 : ℝ) * 3 ^ d)
      refine this.congr (fun j => ?_)
      simp only [b, mul_pow]
      ring
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) hsumm] at hsum
    exact lt_of_le_of_lt hsum ENNReal.ofReal_lt_top

end LRDP_PRV

open LowRandomnessDP.KNorm

theorem solution {D : Type} {d : ℕ} (K : Set (Vec d)) (hK : IsBody K)
    (P : CellPartition d) (k : ℕ → ℕ) (ρ : ℝ) (hP : IsMSSP K P k ρ)
    (ε : ℝ) (hε : 0 < ε) (adj : D → D → Prop) (hadj : Std.Symm adj)
    (f : D → Vec d) (hf : SensitivityOne adj K f) :
    (∀ c : P.Cell, ∀ x y, adj x y →
      |cellDistance K P c (f x) - cellDistance K P c (f y)| ≤ 1) ∧
    (∀ x, Normalizable ε (fun c => cellDistance K P c (f x))) ∧
    (∀ x, IsProbabilityMeasure (expPart K P ε (f x))) ∧
    PureDP adj ε (fun x => expPart K P ε (f x)) := by
  have hsens : ∀ c : P.Cell, ∀ x y, adj x y →
      |cellDistance K P c (f x) - cellDistance K P c (f y)| ≤ 1 := by
    intro c x y hxy
    have h1 := LRDP_PRV.cd_lip K hK P c (f x) (f y)
    have h2 := LRDP_PRV.cd_lip K hK P c (f y) (f x)
    have h3 := hf x y hxy
    have h4 : kNorm K (f y - f x) = kNorm K (f x - f y) := by
      rw [← (LowRandomnessDP.KNorm.Aux.kNorm_basic K hK).2.2.1 (f x - f y), neg_sub]
    rw [abs_le]
    constructor <;> linarith
  have hnorm : ∀ x, Normalizable ε (fun c => cellDistance K P c (f x)) :=
    fun x => LRDP_PRV.normalizable K hK P k ρ hP ε hε (f x)
  refine ⟨hsens, hnorm, fun x => LRDP_PRV.gibbs_prob ε _ _ (hnorm x), ?_⟩
  intro x y hxy E hE
  exact LRDP_PRV.gibbs_dp ε hε _ _ P.representative (hnorm x) (hnorm y)
    (fun c => hsens c x y hxy) E hE
