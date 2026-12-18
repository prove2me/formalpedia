-- Prove2me | solution 1 for QuantileDisclosure.lemma_4_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T06:19:41.805699+00:00
-- url     : https://prove2.me/submissions/eb4201c4-8bdd-4b35-8aed-660c311bdbc7

import Definitions.hex_98.hex_5d.Def_QuantileDisclosure_Rdd

noncomputable section
open MeasureTheory Set Function
open scoped ENNReal NNReal

namespace QuantileDisclosure

/-- Measure of an upper set is the sup of measures of the principal up-sets it contains. -/
theorem measure_upperSet_le (μ : Measure Quality) (A : Set Quality) (hA : IsUpperSet A) :
    μ A ≤ ⨆ θ₁ ∈ A, μ {θ | θ₁ ≤ θ} := by
  by_cases hmin : ∃ a ∈ A, ∀ b ∈ A, a ≤ b
  · obtain ⟨a, ha, hab⟩ := hmin
    calc μ A ≤ μ {θ | a ≤ θ} := measure_mono (fun b hb => hab b hb)
      _ ≤ ⨆ θ₁ ∈ A, μ {θ | θ₁ ≤ θ} := le_iSup₂ (f := fun θ₁ _ => μ {θ | θ₁ ≤ θ}) a ha
  · push Not at hmin
    set S : Set Quality := {θ₁ | θ₁ ∈ A ∧ ∃ q : ℚ, (θ₁ : ℝ) = q} with hS
    have hSc : S.Countable := by
      have : S ⊆ (fun q : ℚ => (clampQuality (q : ℝ))) '' univ := by
        rintro θ ⟨_, q, hq⟩
        refine ⟨q, trivial, ?_⟩
        apply Subtype.ext
        simp only [clampQuality, ← hq]
        rw [min_eq_right θ.2.2, max_eq_right θ.2.1]
      exact (countable_univ.image _).mono this
    have hsub : A ⊆ ⋃ θ₁ ∈ S, {θ | θ₁ ≤ θ} := by
      intro b hb
      obtain ⟨a, ha, hab⟩ := hmin b hb
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show (a : ℝ) < b from hab)
      have hq0 : (0 : ℝ) ≤ q := le_trans a.2.1 hq1.le
      have hq1' : (q : ℝ) ≤ 1 := le_trans hq2.le b.2.2
      let θq : Quality := ⟨q, hq0, hq1'⟩
      have hθqA : θq ∈ A := hA (show a ≤ θq from Subtype.mk_le_mk.mpr hq1.le) ha
      simp only [mem_iUnion, mem_ofPred_eq]
      exact ⟨θq, ⟨hθqA, q, rfl⟩, Subtype.mk_le_mk.mpr hq2.le⟩
    have hdir : DirectedOn ((· ⊆ ·) on fun θ₁ : Quality => {θ : Quality | θ₁ ≤ θ}) S := by
      intro x hx y hy
      refine ⟨if x ≤ y then x else y, ?_, ?_, ?_⟩
      · split_ifs <;> assumption
      · intro θ hθ; simp only [mem_ofPred_eq] at hθ ⊢; split_ifs with h
        · exact hθ
        · exact le_trans (le_of_lt (not_le.mp h)) hθ
      · intro θ hθ; simp only [mem_ofPred_eq] at hθ ⊢; split_ifs with h
        · exact le_trans h hθ
        · exact hθ
    calc μ A ≤ μ (⋃ θ₁ ∈ S, {θ | θ₁ ≤ θ}) := measure_mono hsub
      _ = ⨆ θ₁ ∈ S, μ {θ | θ₁ ≤ θ} := measure_biUnion_eq_iSup hSc hdir
      _ ≤ ⨆ θ₁ ∈ A, μ {θ | θ₁ ≤ θ} := by
        apply iSup₂_le
        intro θ₁ hθ₁
        exact le_iSup₂ (f := fun θ₁ _ => μ {θ | θ₁ ≤ θ}) θ₁ hθ₁.1

/-- The cutoff-type revenue `D{θ ≥ θ₁} · v(θ₁,x)`. -/
def cutoffRevenue (v : Valuation) (D : ProbabilityMeasure Quality) (θ₁ x : Quality) : ℝ≥0∞ :=
  (D : Measure Quality) {θ | θ₁ ≤ θ} * (v θ₁ x : ℝ≥0∞)

theorem cutoffRevenue_le (v : Valuation) (hmono : ∀ ω, Monotone (fun θ => v θ ω))
    (D : ProbabilityMeasure Quality) (θ₁ x : Quality) :
    cutoffRevenue v D θ₁ x ≤ postedPriceRevenue v D x := by
  unfold cutoffRevenue postedPriceRevenue
  refine le_trans ?_ (le_iSup _ (v θ₁ x))
  rw [mul_comm]
  refine mul_le_mul_right (measure_mono ?_) _
  intro θ hθ
  exact hmono x hθ

theorem postedPriceRevenue_eq_iSup (v : Valuation) (hmono : ∀ ω, Monotone (fun θ => v θ ω))
    (D : ProbabilityMeasure Quality) (x : Quality) :
    postedPriceRevenue v D x = ⨆ θ₁, cutoffRevenue v D θ₁ x := by
  apply le_antisymm
  · unfold postedPriceRevenue
    apply iSup_le
    intro p
    set A : Set Quality := {θ | p ≤ v θ x}
    have hA : IsUpperSet A := fun a b hab ha => le_trans ha (hmono x hab)
    calc (p : ℝ≥0∞) * (D : Measure Quality) A
        ≤ (p : ℝ≥0∞) * ⨆ θ₁ ∈ A, (D : Measure Quality) {θ | θ₁ ≤ θ} := by
          gcongr; exact measure_upperSet_le _ A hA
      _ = ⨆ θ₁ ∈ A, (p : ℝ≥0∞) * (D : Measure Quality) {θ | θ₁ ≤ θ} := by
          rw [ENNReal.mul_iSup]; congr 1; ext θ₁; rw [ENNReal.mul_iSup]
      _ ≤ ⨆ θ₁, cutoffRevenue v D θ₁ x := by
          apply iSup₂_le
          intro θ₁ hθ₁
          refine le_trans ?_ (le_iSup _ θ₁)
          unfold cutoffRevenue
          rw [mul_comm]
          gcongr
          exact_mod_cast hθ₁
  · exact iSup_le fun θ₁ => cutoffRevenue_le v hmono D θ₁ x


theorem postedPriceRevenue_le_one (v : Valuation) (hmono : ∀ ω, Monotone (fun θ => v θ ω))
    (D : ProbabilityMeasure Quality) (x : Quality) :
    postedPriceRevenue v D x ≤ (v qOne x : ℝ≥0∞) := by
  rw [postedPriceRevenue_eq_iSup v hmono]
  apply iSup_le
  intro θ₁
  unfold cutoffRevenue
  calc (D : Measure Quality) {θ | θ₁ ≤ θ} * (v θ₁ x : ℝ≥0∞) ≤ 1 * (v qOne x : ℝ≥0∞) := by
        gcongr
        · exact prob_le_one (μ := (D : Measure Quality))
        · exact_mod_cast hmono x (show θ₁ ≤ qOne from θ₁.2.2)
    _ = _ := one_mul _

theorem postedPriceRevenue_ne_top (v : Valuation) (hmono : ∀ ω, Monotone (fun θ => v θ ω))
    (D : ProbabilityMeasure Quality) (x : Quality) : postedPriceRevenue v D x ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.coe_ne_top (postedPriceRevenue_le_one v hmono D x)

theorem linear_affine (v : Valuation) (hv : IsLinearValuation v) (θ : Quality) (x y z : Quality)
    (t : ℝ) (hz : (z : ℝ) = t * (x : ℝ) + (1 - t) * (y : ℝ)) :
    (v θ z : ℝ) = t * (v θ x : ℝ) + (1 - t) * (v θ y : ℝ) := by
  obtain ⟨a, b, hab⟩ := hv.1 θ
  rw [hab z, hab x, hab y, hz]; ring

theorem linear_lower (v : Valuation) (hv : IsLinearValuation v) (θ x : Quality) :
    (x : ℝ) * (v θ qOne : ℝ) ≤ (v θ x : ℝ) := by
  obtain ⟨a, b, hab⟩ := hv.1 θ
  have h0 := hab qZero
  have hb : 0 ≤ b := by
    have : (0 : ℝ) ≤ (v θ qZero : ℝ) := NNReal.coe_nonneg _
    simp only [qZero] at h0
    linarith
  rw [hab qOne, hab x]
  simp only [qOne]
  have := x.2.2
  nlinarith

theorem postedPriceRevenue_mono (v : Valuation) (hv : IsLinearValuation v)
    (D : ProbabilityMeasure Quality) : Monotone (postedPriceRevenue v D) := by
  intro x y hxy
  unfold postedPriceRevenue
  apply iSup_mono
  intro p
  refine mul_le_mul_right (measure_mono (μ := (D : Measure Quality)) ?_) _
  intro θ hθ
  exact le_trans hθ (hv.2.1 θ hxy)

theorem postedPriceRevenue_convex (v : Valuation) (hv : IsLinearValuation v)
    (D : ProbabilityMeasure Quality) (x y z : Quality) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hz : (z : ℝ) = t * (x : ℝ) + (1 - t) * (y : ℝ)) :
    postedPriceRevenue v D z ≤
      ENNReal.ofReal t * postedPriceRevenue v D x +
        ENNReal.ofReal (1 - t) * postedPriceRevenue v D y := by
  rw [postedPriceRevenue_eq_iSup v hv.2.2 D z]
  apply iSup_le
  intro θ₁
  unfold cutoffRevenue
  have hvz : (v θ₁ z : ℝ≥0∞) =
      ENNReal.ofReal t * (v θ₁ x : ℝ≥0∞) + ENNReal.ofReal (1 - t) * (v θ₁ y : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal (p := v θ₁ x),
      ← ENNReal.ofReal_coe_nnreal (p := v θ₁ y), ← ENNReal.ofReal_mul ht0,
      ← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_add (by positivity)
      (by have := NNReal.coe_nonneg (v θ₁ y); nlinarith), linear_affine v hv θ₁ x y z t hz]
  rw [hvz, mul_add, mul_left_comm, mul_left_comm ((D : Measure Quality) {θ | θ₁ ≤ θ})]
  exact add_le_add (mul_le_mul_right (cutoffRevenue_le v hv.2.2 D θ₁ x) _)
    (mul_le_mul_right (cutoffRevenue_le v hv.2.2 D θ₁ y) _)

theorem postedPriceRevenue_lower (v : Valuation) (hv : IsLinearValuation v)
    (D : ProbabilityMeasure Quality) (x : Quality) :
    ENNReal.ofReal (x : ℝ) * postedPriceRevenue v D qOne ≤ postedPriceRevenue v D x := by
  rw [postedPriceRevenue_eq_iSup v hv.2.2 D qOne, ENNReal.mul_iSup]
  apply iSup_le
  intro θ₁
  refine le_trans ?_ (cutoffRevenue_le v hv.2.2 D θ₁ x)
  unfold cutoffRevenue
  rw [mul_left_comm]
  gcongr
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal (p := v θ₁ x),
    ← ENNReal.ofReal_mul x.2.1]
  exact ENNReal.ofReal_le_ofReal (linear_lower v hv θ₁ x)

end QuantileDisclosure

open QuantileDisclosure

theorem solution (v : Valuation) (hv : IsLinearValuation v)
    (D : ProbabilityMeasure Quality) :
    (∀ x, 0 ≤ postedPriceRevenueReal v D x) ∧
      Monotone (postedPriceRevenueReal v D) ∧
      ConvexQuality (postedPriceRevenueReal v D) ∧
      ∀ x : Quality,
        (x : ℝ) * postedPriceRevenueReal v D qOne ≤ postedPriceRevenueReal v D x := by
  have hfin := postedPriceRevenue_ne_top v hv.2.2 D
  refine ⟨fun x => ENNReal.toReal_nonneg, ?_, ?_, ?_⟩
  · intro x y hxy
    exact ENNReal.toReal_mono (hfin y) (postedPriceRevenue_mono v hv D hxy)
  · intro x y z t ht0 ht1 hz
    unfold postedPriceRevenueReal
    have h := postedPriceRevenue_convex v hv D x y z t ht0 ht1 hz
    have := ENNReal.toReal_mono (by
      exact ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin x),
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin y)⟩) h
    rwa [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin x))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin y)), ENNReal.toReal_mul,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal ht0, ENNReal.toReal_ofReal (by linarith)] at this
  · intro x
    unfold postedPriceRevenueReal
    have := ENNReal.toReal_mono (hfin x) (postedPriceRevenue_lower v hv D x)
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal x.2.1] at this

