-- Prove2me | solution 1 for GlobalTheory.ZH.FieldOfTest.isComplete_range_fractionRing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T06:37:47.489993+00:00
-- url     : https://prove2.me/submissions/d11d3bd4-e6d3-4468-a51f-d7aa7c2ec05a

import Mathlib
import Definitions.hex_16.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_BaseFacts
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_bf.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TestFieldFiniteOverPadic
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH Classical
attribute [local instance] SplitExt.free SplitExt.finite MvPolynomial.gradedAlgebra
namespace GlobalTheory.ZH.FieldOfTest
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry in
open scoped CategoryTheory.Obj in
open IntermediateField in
variable (V F : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [NormedField F] [Algebra (FractionRing V) F] in
variable (V F : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [NormedField F] [Algebra (FractionRing V) F] in
private lemma norm_uniformizer_pos_and_lt_one
    (h : ∀ x : FractionRing V, ‖algebraMap _ F x‖ ≤ 1 ↔
      x ∈ Set.range (algebraMap V (FractionRing V))) {ϖ : V} (hϖ : Irreducible ϖ) :
    0 < ‖algebraMap _ F (algebraMap V (FractionRing V) ϖ)‖ ∧
      ‖algebraMap _ F (algebraMap V (FractionRing V) ϖ)‖ < 1 := by
  have h0 : algebraMap V (FractionRing V) ϖ ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective V (FractionRing V))).2 hϖ.ne_zero
  refine ⟨norm_pos_iff.2 ((map_ne_zero _).2 h0), lt_of_not_ge fun hge => hϖ.not_isUnit ?_⟩
  have hle : ‖algebraMap _ F (algebraMap V (FractionRing V) ϖ)⁻¹‖ ≤ 1 := by
    rw [map_inv₀, norm_inv]
    exact inv_le_one_of_one_le₀ hge
  obtain ⟨z, hz⟩ := (h _).1 hle
  refine IsUnit.of_mul_eq_one z ?_
  apply IsFractionRing.injective V (FractionRing V)
  rw [map_mul, map_one, hz]
  exact mul_inv_cancel₀ h0
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry in
open scoped CategoryTheory.Obj in
open IntermediateField in
variable (V F : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [NormedField F] [Algebra (FractionRing V) F] in
variable (V F : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [NormedField F] [Algebra (FractionRing V) F] in
private lemma dvd_of_norm_le_pow
    (h : ∀ x : FractionRing V, ‖algebraMap _ F x‖ ≤ 1 ↔
      x ∈ Set.range (algebraMap V (FractionRing V))) {ϖ : V} (hϖ : Irreducible ϖ) (n : ℕ) (x : V)
    (hx : ‖algebraMap _ F (algebraMap V (FractionRing V) x)‖ ≤
      ‖algebraMap _ F (algebraMap V (FractionRing V) ϖ)‖ ^ n) : ϖ ^ n ∣ x := by
  have h0 : algebraMap V (FractionRing V) ϖ ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective V (FractionRing V))).2 hϖ.ne_zero
  have hpos := (norm_uniformizer_pos_and_lt_one V F h hϖ).1
  have hle : ‖algebraMap _ F (algebraMap V (FractionRing V) x /
      algebraMap V (FractionRing V) ϖ ^ n)‖ ≤ 1 := by
    rw [map_div₀, norm_div, map_pow, norm_pow]
    exact div_le_one_of_le₀ hx (by positivity)
  obtain ⟨z, hz⟩ := (h _).1 hle
  refine ⟨z, IsFractionRing.injective V (FractionRing V) ?_⟩
  rw [map_mul, map_pow, hz, mul_div_cancel₀ _ (pow_ne_zero _ h0)]
end GlobalTheory.ZH.FieldOfTest
end

set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH Classical
attribute [local instance] SplitExt.free SplitExt.finite MvPolynomial.gradedAlgebra
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.FieldOfTest
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open IntermediateField
namespace GlobalTheory.ZH.FieldOfTest
namespace _root_.GlobalTheory.ZH.FieldOfTest
theorem _root_.solution (V F : Type) [CommRing V] [IsDomain V]
    [IsDiscreteValuationRing V]
    [IsAdicComplete (IsLocalRing.maximalIdeal V) V] [NormedField F] [Algebra (FractionRing V) F]
    (h : ∀ x : FractionRing V, ‖algebraMap _ F x‖ ≤ 1 ↔
      x ∈ Set.range (algebraMap V (FractionRing V))) :
    IsComplete (Set.range (algebraMap (FractionRing V) F)) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible V
  set ιV := algebraMap V (FractionRing V) with hιV
  set φ := algebraMap (FractionRing V) F with hφ
  obtain ⟨hc0, hc1⟩ := norm_uniformizer_pos_and_lt_one V F h hϖ
  set c := ‖φ (ιV ϖ)‖ with hc
  have h0 : ιV ϖ ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective V (FractionRing V))).2 hϖ.ne_zero
  have hnorm_dvd : ∀ (n : ℕ) (y : V), ϖ ^ n ∣ y → ‖φ (ιV y)‖ ≤ c ^ n := by
    rintro n y ⟨z, rfl⟩
    rw [map_mul, map_mul, norm_mul, map_pow, map_pow, norm_pow]
    exact mul_le_of_le_one_right (by positivity) ((h _).2 ⟨z, rfl⟩)
  rw [← completeSpace_coe_iff_isComplete]
  apply Metric.complete_of_cauchySeq_tendsto
  intro u hu
  set v : ℕ → F := fun n => (u n : F) with hv
  have hvc : CauchySeq v := uniformContinuous_subtype_val.comp_cauchySeq hu
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.1 hvc.isBounded_range
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show 0 < 1 / (|B| + 1) by positivity) hc1
  have hw : ∀ n, ∃ x : V, φ (ιV x) = φ (ιV ϖ) ^ k * v n := by
    intro n
    obtain ⟨t, ht⟩ := (u n).2
    have hle' : ‖φ (ιV ϖ ^ k * t)‖ ≤ 1 := by
      rw [map_mul, norm_mul, map_pow, norm_pow, ht]
      have hBn : ‖v n‖ ≤ |B| + 1 := (hB _ ⟨n, rfl⟩).trans (by linarith [le_abs_self B])
      calc c ^ k * ‖v n‖ ≤ c ^ k * (|B| + 1) := by gcongr
        _ ≤ 1 / (|B| + 1) * (|B| + 1) := by gcongr
        _ = 1 := by field_simp
    obtain ⟨x, hx⟩ := (h _).1 hle'
    exact ⟨x, by rw [hx, map_mul, map_pow, ht]⟩
  choose x hx using hw
  have hxc : ∀ m : ℕ, ∃ N, ∀ a ≥ N, ∀ b ≥ N, ϖ ^ m ∣ x a - x b := by
    intro m
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hvc (c ^ m / c ^ k) (by positivity)
    refine ⟨N, fun a ha b hb => dvd_of_norm_le_pow V F h hϖ m _ ?_⟩
    have hd := hN a ha b hb
    rw [dist_eq_norm] at hd
    rw [map_sub, map_sub, hx, hx, ← mul_sub, norm_mul, norm_pow]
    have := (lt_div_iff₀' (by positivity : (0:ℝ) < c ^ k)).1 hd
    exact this.le
  choose N hN using hxc
  set M : ℕ → ℕ := fun m => (Finset.range (m + 1)).sup N + m with hM
  have hMN : ∀ m, N m ≤ M m := fun m =>
    (Finset.le_sup (Finset.mem_range.2 (Nat.lt_succ_self m))).trans (Nat.le_add_right _ _)
  have hMmono : StrictMono M := by
    refine strictMono_nat_of_lt_succ fun m => ?_
    have : (Finset.range (m + 1)).sup N ≤ (Finset.range (m + 1 + 1)).sup N :=
      Finset.sup_mono (Finset.range_mono (Nat.le_succ _))
    simp only [hM]
    omega
  obtain ⟨ℓ, hℓ⟩ := IsPrecomplete.prec (I := IsLocalRing.maximalIdeal V) (M := V)
    IsAdicComplete.toIsPrecomplete (f := fun m => x (M m)) (by
      intro m n hmn
      rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, hϖ.maximalIdeal_eq,
        Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      exact hN m _ (hMN m) _ ((hMN m).trans (hMmono.monotone hmn)))
  have hlim : Filter.Tendsto (fun m => v (M m)) Filter.atTop
      (nhds (φ (ιV ℓ) / φ (ιV ϖ) ^ k)) := by
    have hdiff : Filter.Tendsto (fun m => φ (ιV (x (M m)))) Filter.atTop (nhds (φ (ιV ℓ))) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun m => ?_)
        (tendsto_pow_atTop_nhds_zero_of_lt_one hc0.le hc1)
      rw [← map_sub, ← map_sub]
      apply hnorm_dvd
      have := hℓ m
      rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, hϖ.maximalIdeal_eq,
        Ideal.span_singleton_pow, Ideal.mem_span_singleton] at this
      exact this
    have hk0 : φ (ιV ϖ) ^ k ≠ 0 := pow_ne_zero _ ((map_ne_zero _).2 h0)
    refine (hdiff.div_const (φ (ιV ϖ) ^ k)).congr fun m => ?_
    simp only [hx]
    field_simp
  refine ⟨⟨φ (ιV ℓ / ιV ϖ ^ k), ιV ℓ / ιV ϖ ^ k, rfl⟩, ?_⟩
  rw [tendsto_subtype_rng]
  have := tendsto_nhds_of_cauchySeq_of_subseq hvc hMmono.tendsto_atTop hlim
  simpa [map_div₀, map_pow] using this
end _root_.GlobalTheory.ZH.FieldOfTest
end GlobalTheory.ZH.FieldOfTest
