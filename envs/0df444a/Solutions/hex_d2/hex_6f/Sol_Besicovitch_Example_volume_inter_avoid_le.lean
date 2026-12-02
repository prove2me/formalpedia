-- Prove2me | solution 1 for Besicovitch.Example.volume_inter_avoid_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:16:23.454284+00:00
-- url     : https://prove2.me/submissions/e3ac792c-976c-478d-9e84-faa4bbe2daa8

module
public import Definitions.hex_00.hex_2c.Def_Besicovitch_Example_Density
public import Definitions.hex_eb.hex_07.Def_Besicovitch_Example_Recursion
public import Mathlib.Analysis.PSeries
public import Definitions.hex_3b.hex_4e.Def_Besicovitch_Example_Zero
public import Theorems.hex_6b.hex_4b.Thm_Besicovitch_Example_volume_ne_top_of_subset_Icc
public import Theorems.hex_1d.hex_71.Thm_Besicovitch_Example_two_mul_margin_div_cellLength
public import Theorems.hex_d1.hex_d7.Thm_Besicovitch_Example_measurableSet_hole
public import Theorems.hex_ca.hex_5f.Thm_Besicovitch_Example_volume_hole
public import Theorems.hex_34.hex_dc.Thm_Besicovitch_Example_disjoint_hole_avoid
public import Theorems.hex_c9.hex_6b.Thm_Besicovitch_Example_pairwiseDisjoint_hole
public import Theorems.hex_bc.hex_ab.Thm_Besicovitch_Example_cellLength_pos
public import Theorems.hex_17.hex_0c.Thm_Besicovitch_Example_graphMap_apply_one
public import Theorems.hex_d7.hex_ae.Thm_Besicovitch_Example_graphMap_apply_zero
public import Theorems.hex_ed.hex_91.Thm_Besicovitch_Example_margin_le_half
public import Theorems.hex_02.hex_cf.Thm_Besicovitch_Example_margin_pos
attribute [local simp] Besicovitch.Example.graphMap_apply_one
attribute [local simp] Besicovitch.Example.graphMap_apply_zero



set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
open Besicovitch Besicovitch.Example
namespace Besicovitch.Example
theorem _root_.solution {L : ℝ} (hL : 0 ≤ L) {m : ℕ} (hm : 1 ≤ m) {S : Set ℝ}
    (hS : S.OrdConnected) (hS1 : S ⊆ Icc 0 1) :
    (volume (S ∩ avoid L m)).toReal ≤
      (1 - 1 / (m * (L + 1))) * (volume S).toReal + 4 * margin L m := by
  have hαpos := cellLength_pos m
  have hμpos := margin_pos hL hm
  have hμα := margin_le_half hL hm
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hratio := two_mul_margin_div_cellLength hL hm
  have hfin := volume_ne_top_of_subset_Icc hS1
  have hfin' : volume (S ∩ avoid L m) ≠ ⊤ :=
    volume_ne_top_of_subset_Icc (inter_subset_left.trans hS1)
  have hcpos : 0 ≤ 1 / ((m : ℝ) * (L + 1)) := by positivity
  have hc : 1 / ((m : ℝ) * (L + 1)) ≤ 1 := by
    rw [div_le_one (by positivity)]; nlinarith
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp only [empty_inter, measure_empty, ENNReal.toReal_zero, mul_zero, zero_add]
    positivity
  -- the endpoints of `S`
  have hbb : BddBelow S := ⟨0, fun x hx ↦ (hS1 hx).1⟩
  have hba : BddAbove S := ⟨1, fun x hx ↦ (hS1 hx).2⟩
  have huv : sInf S ≤ sSup S := csInf_le_csSup hne hbb hba
  have hSuv : S ⊆ Icc (sInf S) (sSup S) := fun x hx ↦ ⟨csInf_le hbb hx, le_csSup hba hx⟩
  have huvS : Ioo (sInf S) (sSup S) ⊆ S := by
    rintro y ⟨hy1, hy2⟩
    obtain ⟨a, ha, hay⟩ := exists_lt_of_csInf_lt hne hy1
    obtain ⟨b, hb, hyb⟩ := exists_lt_of_lt_csSup hne hy2
    exact hS.out ha hb ⟨hay.le, hyb.le⟩
  have hℓ : (volume S).toReal ≤ sSup S - sInf S := by
    refine ENNReal.toReal_le_of_le_ofReal (by linarith) ?_
    rw [← Real.volume_Icc]; exact measure_mono hSuv
  -- the holes inside `S`: indices `k` with `sInf S + margin ≤ k α ≤ sSup S - margin`
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = (sInf S + margin L m) / cellLength m := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = (sSup S - margin L m) / cellLength m := ⟨_, rfl⟩
  obtain ⟨I, hI⟩ : ∃ I : Finset ℤ, I = Finset.Icc ⌈A⌉ ⌊B⌋ := ⟨_, rfl⟩
  have hIS : ∀ k ∈ I, hole L m k ⊆ S := by
    intro k hk
    rw [hI, Finset.mem_Icc, Int.ceil_le, Int.le_floor, hA, hB, div_le_iff₀ hαpos,
      le_div_iff₀ hαpos] at hk
    intro x hx
    simp only [hole, gridPoint, mem_Ioo] at hx
    exact huvS ⟨by linarith [hk.1, hx.1], by linarith [hk.2, hx.2]⟩
  have hmeas : MeasurableSet (⋃ k ∈ I, hole L m k) :=
    Finset.measurableSet_biUnion _ fun k _ ↦ measurableSet_hole L m k
  have hdisj : Disjoint (S ∩ avoid L m) (⋃ k ∈ I, hole L m k) := by
    rw [disjoint_iUnion₂_right]
    intro k _
    exact (disjoint_hole_avoid L m k).symm.mono_left inter_subset_right
  have hvolU : volume (⋃ k ∈ I, hole L m k) = I.card * ENNReal.ofReal (2 * margin L m) := by
    rw [measure_biUnion_finset (pairwiseDisjoint_hole hL hm I) fun k _ ↦ measurableSet_hole L m k]
    simp only [volume_hole, Finset.sum_const, nsmul_eq_mul]
  have hU : volume (⋃ k ∈ I, hole L m k) ≠ ⊤ := by
    rw [hvolU]; exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top
  have hunion : volume (S ∩ avoid L m) + volume (⋃ k ∈ I, hole L m k) ≤ volume S := by
    rw [← measure_union hdisj hmeas]
    exact measure_mono (union_subset inter_subset_left (iUnion₂_subset hIS))
  -- in real numbers: the removed holes account for `card I * 2 * margin`
  have hreal : (volume (S ∩ avoid L m)).toReal + I.card * (2 * margin L m) ≤
      (volume S).toReal := by
    have := ENNReal.toReal_mono hfin hunion
    rwa [ENNReal.toReal_add hfin' hU, hvolU, ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal (by positivity)] at this
  -- counting the holes
  have hcard : B - A - 1 ≤ I.card := by
    have h1 : ((⌊B⌋ + 1 - ⌈A⌉ : ℤ) : ℝ) ≤ I.card := by
      rw [hI, Int.card_Icc]; exact_mod_cast Int.self_le_toNat _
    push_cast at h1
    linarith [Int.lt_floor_add_one B, Int.ceil_lt_add_one A]
  have hBA : B - A = (sSup S - sInf S) / cellLength m - 2 * margin L m / cellLength m := by
    rw [hA, hB]; ring
  rw [hratio] at hBA
  have hkey : (sSup S - sInf S) * (1 / ((m : ℝ) * (L + 1))) - 4 * margin L m ≤
      I.card * (2 * margin L m) := by
    have h3 : ((sSup S - sInf S) / cellLength m - 2) * (2 * margin L m) ≤
        I.card * (2 * margin L m) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h4 : (sSup S - sInf S) / cellLength m * (2 * margin L m) =
        (sSup S - sInf S) * (1 / ((m : ℝ) * (L + 1))) := by
      rw [← hratio]; ring
    linarith
  have hℓc : (volume S).toReal * (1 / ((m : ℝ) * (L + 1))) ≤
      (sSup S - sInf S) * (1 / ((m : ℝ) * (L + 1))) := mul_le_mul_of_nonneg_right hℓ hcpos
  linarith
end Besicovitch.Example
