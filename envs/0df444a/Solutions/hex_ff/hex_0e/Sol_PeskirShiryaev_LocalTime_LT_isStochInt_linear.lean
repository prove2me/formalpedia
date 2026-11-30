-- Prove2me | solution 1 for PeskirShiryaev.LocalTime.LT.isStochInt_linear
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:54:40.09667+00:00
-- url     : https://prove2.me/submissions/ddc684cb-7ec1-4c1d-8e93-e2193b30b923

import Definitions.hex_19.hex_8c.Def_PeskirShiryaev_LocalTime_LTBasic
import Theorems.hex_f1.hex_1b.Thm_PeskirShiryaev_LocalTime_LT_intClock_value
import Theorems.hex_9c.hex_5d.Thm_PeskirShiryaev_LocalTime_LT_clockIntegral_intClock
import Theorems.hex_e1.hex_ef.Thm_PeskirShiryaev_LocalTime_LT_integrableOn_intClock_iff
import Theorems.hex_01.hex_f6.Thm_PeskirShiryaev_LocalTime_LT_clockIntegral_clockAdd
import Theorems.hex_19.hex_b4.Thm_PeskirShiryaev_LocalTime_LT_integrableOn_of_bound
import Theorems.hex_21.hex_6b.Thm_PeskirShiryaev_LocalTime_LT_adapted_clockIntegral
import Theorems.hex_35.hex_ca.Thm_PeskirShiryaev_LocalTime_LT_clm_add
import Theorems.hex_4e.hex_10.Thm_PeskirShiryaev_LocalTime_LT_clm_const_mul
import Theorems.hex_70.hex_b2.Thm_PeskirShiryaev_LocalTime_LT_clm_sub
import Theorems.hex_db.hex_f8.Thm_PeskirShiryaev_LocalTime_LT_clm_congr
import Theorems.hex_c8.hex_5d.Thm_PeskirShiryaev_LocalTime_LT_clm_nonneg_eq_zero
import Theorems.hex_68.hex_2c.Thm_PeskirShiryaev_LocalTime_LT_isStochInt_rsum
import Theorems.hex_79.hex_7d.Thm_PeskirShiryaev_LocalTime_LT_isStochInt_limit
import Definitions.hex_67.hex_f1.Def_EthierKurtz_IsSourceLocalMartingale

section

open MeasureTheory Filter Finset
open scoped NNReal ENNReal Topology

namespace EthierKurtz.ItoAux

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

def Bdd (f : Ω → ℝ) : Prop := ∃ B, ∀ ω, |f ω| ≤ B

lemma Bdd.add {f g : Ω → ℝ} (hf : Bdd f) (hg : Bdd g) : Bdd (fun ω => f ω + g ω) := by
  obtain ⟨A, hA⟩ := hf; obtain ⟨B, hB⟩ := hg
  exact ⟨A + B, fun ω => (abs_add_le _ _).trans (add_le_add (hA ω) (hB ω))⟩

lemma Bdd.sub {f g : Ω → ℝ} (hf : Bdd f) (hg : Bdd g) : Bdd (fun ω => f ω - g ω) := by
  obtain ⟨A, hA⟩ := hf; obtain ⟨B, hB⟩ := hg
  exact ⟨A + B, fun ω => (abs_sub _ _).trans (add_le_add (hA ω) (hB ω))⟩

lemma Bdd.mul {f g : Ω → ℝ} (hf : Bdd f) (hg : Bdd g) : Bdd (fun ω => f ω * g ω) := by
  obtain ⟨A, hA⟩ := hf; obtain ⟨B, hB⟩ := hg
  refine ⟨A * B, fun ω => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (hA ω) (hB ω) (abs_nonneg _) ((abs_nonneg _).trans (hA ω))

lemma Bdd.const (c : ℝ) : Bdd (fun _ : Ω => c) := ⟨|c|, fun _ => le_rfl⟩

lemma Bdd.sum {ι : Type*} (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Bdd (f i)) :
    Bdd (fun ω => ∑ i ∈ s, f i ω) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun ω => by simp⟩
  | insert a s ha ih =>
    have h1 := hf a (mem_insert_self a s)
    have h2 := ih (fun i hi => hf i (mem_insert_of_mem hi))
    simpa [Finset.sum_insert ha] using h1.add h2

lemma Bdd.integrable {P : Measure Ω} [IsFiniteMeasure P] {f : Ω → ℝ} (hf : Bdd f)
    (hm : AEStronglyMeasurable f P) : Integrable f P := by
  obtain ⟨B, hB⟩ := hf
  exact Integrable.of_bound hm B (ae_of_all _ fun ω => by simpa [Real.norm_eq_abs] using hB ω)

def OrthoIncr (P : Measure Ω) (𝒢 : Filtration ℕ m0) (Y : ℕ → Ω → ℝ) : Prop :=
  ∀ l (W : Ω → ℝ), StronglyMeasurable[𝒢 l] W → Bdd W →
    ∫ ω, W ω * (Y (l + 1) ω - Y l ω) ∂P = 0

variable {P : Measure Ω} [IsFiniteMeasure P] {𝒢 : Filtration ℕ m0}

lemma OrthoIncr.integral_mul_sub {Y : ℕ → Ω → ℝ} (hO : OrthoIncr P 𝒢 Y)
    (hY : StronglyAdapted 𝒢 Y) (hYb : ∀ l, Bdd (Y l))
    {l k : ℕ} (hlk : l ≤ k) (W : Ω → ℝ) (hW : StronglyMeasurable[𝒢 l] W) (hWb : Bdd W) :
    ∫ ω, W ω * (Y k ω - Y l ω) ∂P = 0 := by
  induction k, hlk using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hsplit : (fun ω => W ω * (Y (k + 1) ω - Y l ω)) =
        fun ω => W ω * (Y k ω - Y l ω) + W ω * (Y (k + 1) ω - Y k ω) := by
      funext ω; ring
    have hWk : StronglyMeasurable[𝒢 k] W := hW.mono (𝒢.mono hk)
    have hWm : StronglyMeasurable W := hW.mono (𝒢.le l)
    have hYm : ∀ j, StronglyMeasurable (Y j) := fun j => (hY j).mono (𝒢.le j)
    rw [hsplit, integral_add, ih, hO k W hWk hWb, add_zero]
    · exact (hWb.mul ((hYb k).sub (hYb l))).integrable
        ((hWm.mul ((hYm k).sub (hYm l))).aestronglyMeasurable)
    · exact (hWb.mul ((hYb (k+1)).sub (hYb k))).integrable
        ((hWm.mul ((hYm (k+1)).sub (hYm k))).aestronglyMeasurable)

theorem OrthoIncr.integral_sq_transform {Y : ℕ → Ω → ℝ} (hO : OrthoIncr P 𝒢 Y)
    (hY : StronglyAdapted 𝒢 Y) (hYb : ∀ l, Bdd (Y l))
    {D : ℕ → Ω → ℝ} (hD : StronglyAdapted 𝒢 D) (hDb : ∀ l, Bdd (D l)) (K : ℕ) :
    ∫ ω, (∑ l ∈ range K, D l ω * (Y (l + 1) ω - Y l ω)) ^ 2 ∂P =
      ∫ ω, ∑ l ∈ range K, (D l ω) ^ 2 * (Y (l + 1) ω - Y l ω) ^ 2 ∂P := by
  have hYm : ∀ j, StronglyMeasurable (Y j) := fun j => (hY j).mono (𝒢.le j)
  have hDm : ∀ j, StronglyMeasurable (D j) := fun j => (hD j).mono (𝒢.le j)

  have hSm : ∀ K, StronglyMeasurable[𝒢 K]
      (fun ω => ∑ l ∈ range K, D l ω * (Y (l + 1) ω - Y l ω)) := by
    intro K
    refine Finset.stronglyMeasurable_fun_sum _ fun l hl => ?_
    have hl' : l + 1 ≤ K := Finset.mem_range.mp hl
    exact ((hD l).mono (𝒢.mono (by omega))).mul
      (((hY (l+1)).mono (𝒢.mono hl')).sub ((hY l).mono (𝒢.mono (by omega))))
  have hSb : ∀ K, Bdd (fun ω => ∑ l ∈ range K, D l ω * (Y (l + 1) ω - Y l ω)) := fun K =>
    Bdd.sum _ fun l _ => (hDb l).mul ((hYb (l+1)).sub (hYb l))
  induction K with
  | zero => simp
  | succ K ih =>
    simp only [Finset.sum_range_succ]
    have hexp : (fun ω => (∑ l ∈ range K, D l ω * (Y (l + 1) ω - Y l ω) +
        D K ω * (Y (K + 1) ω - Y K ω)) ^ 2) = fun ω =>
        ((∑ l ∈ range K, D l ω * (Y (l + 1) ω - Y l ω)) ^ 2 +
          (2 * ((∑ l ∈ range K, D l ω * (Y (l + 1) ω - Y l ω)) * D K ω) *
            (Y (K + 1) ω - Y K ω))) + (D K ω) ^ 2 * (Y (K + 1) ω - Y K ω) ^ 2 := by
      funext ω; ring
    have hW : StronglyMeasurable[𝒢 K]
        (fun ω => 2 * ((∑ l ∈ range K, D l ω * (Y (l + 1) ω - Y l ω)) * D K ω)) :=
      stronglyMeasurable_const.mul ((hSm K).mul (hD K))
    have hWb : Bdd (fun ω => 2 * ((∑ l ∈ range K, D l ω * (Y (l + 1) ω - Y l ω)) * D K ω)) :=
      (Bdd.const 2).mul ((hSb K).mul (hDb K))
    have i1 : Integrable (fun ω => (∑ l ∈ range K, D l ω * (Y (l + 1) ω - Y l ω)) ^ 2) P := by
      have := (hSb K).mul (hSb K)
      refine (this.integrable ?_).congr (ae_of_all _ fun ω => by ring)
      exact ((hSm K).mono (𝒢.le K)).aestronglyMeasurable.mul
        ((hSm K).mono (𝒢.le K)).aestronglyMeasurable
    have i2 : Integrable (fun ω =>
        2 * ((∑ l ∈ range K, D l ω * (Y (l + 1) ω - Y l ω)) * D K ω) *
            (Y (K + 1) ω - Y K ω)) P :=
      (hWb.mul ((hYb (K+1)).sub (hYb K))).integrable
        ((hW.mono (𝒢.le K)).mul ((hYm (K+1)).sub (hYm K))).aestronglyMeasurable
    have i3 : Integrable (fun ω => (D K ω) ^ 2 * (Y (K + 1) ω - Y K ω) ^ 2) P := by
      have := ((hDb K).mul (hDb K)).mul (((hYb (K+1)).sub (hYb K)).mul ((hYb (K+1)).sub (hYb K)))
      refine (this.integrable ?_).congr (ae_of_all _ fun ω => by ring)
      exact (((hDm K).mul (hDm K)).mul
        (((hYm (K+1)).sub (hYm K)).mul ((hYm (K+1)).sub (hYm K)))).aestronglyMeasurable
    have i4 : Integrable (fun ω => ∑ l ∈ range K, (D l ω) ^ 2 * (Y (l + 1) ω - Y l ω) ^ 2) P := by
      refine integrable_finsetSum _ fun l _ => ?_
      have := ((hDb l).mul (hDb l)).mul (((hYb (l+1)).sub (hYb l)).mul ((hYb (l+1)).sub (hYb l)))
      refine (this.integrable ?_).congr (ae_of_all _ fun ω => by ring)
      exact (((hDm l).mul (hDm l)).mul
        (((hYm (l+1)).sub (hYm l)).mul ((hYm (l+1)).sub (hYm l)))).aestronglyMeasurable
    have i12 : Integrable (fun ω => (∑ l ∈ range K, D l ω * (Y (l + 1) ω - Y l ω)) ^ 2 +
        2 * ((∑ l ∈ range K, D l ω * (Y (l + 1) ω - Y l ω)) * D K ω) *
            (Y (K + 1) ω - Y K ω)) P := i1.add i2
    rw [hexp, integral_add i12 i3, integral_add i1 i2, hO K _ hW hWb, ih,
      integral_add i4 i3]
    simp

theorem OrthoIncr.integral_sq_transform_Ico {Y : ℕ → Ω → ℝ} (hO : OrthoIncr P 𝒢 Y)
    (hY : StronglyAdapted 𝒢 Y) (hYb : ∀ l, Bdd (Y l))
    {D : ℕ → Ω → ℝ} (a : ℕ) (hD : ∀ l, a ≤ l → StronglyMeasurable[𝒢 l] (D l))
    (hDb : ∀ l, Bdd (D l)) (b : ℕ) (hab : a ≤ b) :
    ∫ ω, (∑ l ∈ Ico a b, D l ω * (Y (l + 1) ω - Y l ω)) ^ 2 ∂P =
      ∫ ω, ∑ l ∈ Ico a b, (D l ω) ^ 2 * (Y (l + 1) ω - Y l ω) ^ 2 ∂P := by
  have hYm : ∀ j, StronglyMeasurable (Y j) := fun j => (hY j).mono (𝒢.le j)
  have hDm : ∀ j, a ≤ j → StronglyMeasurable (D j) := fun j hj => (hD j hj).mono (𝒢.le j)
  have hSm : ∀ K, a ≤ K → StronglyMeasurable[𝒢 K]
      (fun ω => ∑ l ∈ Ico a K, D l ω * (Y (l + 1) ω - Y l ω)) := by
    intro K _
    refine Finset.stronglyMeasurable_fun_sum _ fun l hl => ?_
    have hl' := Finset.mem_Ico.mp hl
    exact ((hD l hl'.1).mono (𝒢.mono (by omega))).mul
      (((hY (l+1)).mono (𝒢.mono (by omega))).sub ((hY l).mono (𝒢.mono (by omega))))
  have hSb : ∀ K, Bdd (fun ω => ∑ l ∈ Ico a K, D l ω * (Y (l + 1) ω - Y l ω)) := fun K =>
    Bdd.sum _ fun l _ => (hDb l).mul ((hYb (l+1)).sub (hYb l))
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ K hK ih =>
    simp only [Finset.sum_Ico_succ_top hK]
    have hexp : (fun ω => (∑ l ∈ Ico a K, D l ω * (Y (l + 1) ω - Y l ω) +
        D K ω * (Y (K + 1) ω - Y K ω)) ^ 2) = fun ω =>
        ((∑ l ∈ Ico a K, D l ω * (Y (l + 1) ω - Y l ω)) ^ 2 +
          (2 * ((∑ l ∈ Ico a K, D l ω * (Y (l + 1) ω - Y l ω)) * D K ω) *
            (Y (K + 1) ω - Y K ω))) + (D K ω) ^ 2 * (Y (K + 1) ω - Y K ω) ^ 2 := by
      funext ω; ring
    have hW : StronglyMeasurable[𝒢 K]
        (fun ω => 2 * ((∑ l ∈ Ico a K, D l ω * (Y (l + 1) ω - Y l ω)) * D K ω)) :=
      stronglyMeasurable_const.mul ((hSm K hK).mul (hD K hK))
    have hWb : Bdd (fun ω => 2 * ((∑ l ∈ Ico a K, D l ω * (Y (l + 1) ω - Y l ω)) * D K ω)) :=
      (Bdd.const 2).mul ((hSb K).mul (hDb K))
    have i1 : Integrable (fun ω => (∑ l ∈ Ico a K, D l ω * (Y (l + 1) ω - Y l ω)) ^ 2) P := by
      have := (hSb K).mul (hSb K)
      refine (this.integrable ?_).congr (ae_of_all _ fun ω => by ring)
      exact ((hSm K hK).mono (𝒢.le K)).aestronglyMeasurable.mul
        ((hSm K hK).mono (𝒢.le K)).aestronglyMeasurable
    have i2 : Integrable (fun ω =>
        2 * ((∑ l ∈ Ico a K, D l ω * (Y (l + 1) ω - Y l ω)) * D K ω) *
            (Y (K + 1) ω - Y K ω)) P :=
      (hWb.mul ((hYb (K+1)).sub (hYb K))).integrable
        ((hW.mono (𝒢.le K)).mul ((hYm (K+1)).sub (hYm K))).aestronglyMeasurable
    have i3 : Integrable (fun ω => (D K ω) ^ 2 * (Y (K + 1) ω - Y K ω) ^ 2) P := by
      have := ((hDb K).mul (hDb K)).mul (((hYb (K+1)).sub (hYb K)).mul ((hYb (K+1)).sub (hYb K)))
      refine (this.integrable ?_).congr (ae_of_all _ fun ω => by ring)
      exact (((hDm K hK).mul (hDm K hK)).mul
        (((hYm (K+1)).sub (hYm K)).mul ((hYm (K+1)).sub (hYm K)))).aestronglyMeasurable
    have i4 : Integrable (fun ω => ∑ l ∈ Ico a K, (D l ω) ^ 2 * (Y (l + 1) ω - Y l ω) ^ 2) P := by
      refine integrable_finsetSum _ fun l hl => ?_
      have hl' := (Finset.mem_Ico.mp hl).1
      have := ((hDb l).mul (hDb l)).mul (((hYb (l+1)).sub (hYb l)).mul ((hYb (l+1)).sub (hYb l)))
      refine (this.integrable ?_).congr (ae_of_all _ fun ω => by ring)
      exact (((hDm l hl').mul (hDm l hl')).mul
        (((hYm (l+1)).sub (hYm l)).mul ((hYm (l+1)).sub (hYm l)))).aestronglyMeasurable
    have i12 : Integrable (fun ω => (∑ l ∈ Ico a K, D l ω * (Y (l + 1) ω - Y l ω)) ^ 2 +
        2 * ((∑ l ∈ Ico a K, D l ω * (Y (l + 1) ω - Y l ω)) * D K ω) *
            (Y (K + 1) ω - Y K ω)) P := i1.add i2
    rw [hexp, integral_add i12 i3, integral_add i1 i2, hO K _ hW hWb, ih,
      integral_add i4 i3]
    simp

lemma sq_sum_eq_Ico (a : ℕ → ℝ) (K : ℕ) :
    (∑ l ∈ range K, a l) ^ 2 =
      ∑ l ∈ range K, (a l ^ 2 + 2 * (a l * ∑ j ∈ Ico (l + 1) K, a j)) := by
  induction K with
  | zero => simp
  | succ K ih =>
    have h1 : ∑ l ∈ range (K + 1), (a l ^ 2 + 2 * (a l * ∑ j ∈ Ico (l + 1) (K + 1), a j)) =
        ∑ l ∈ range K, (a l ^ 2 + 2 * (a l * ∑ j ∈ Ico (l + 1) K, a j)) +
          ∑ l ∈ range K, 2 * a l * a K + a K ^ 2 := by
      rw [Finset.sum_range_succ]
      have : ∀ l ∈ range K, a l ^ 2 + 2 * (a l * ∑ j ∈ Ico (l + 1) (K + 1), a j) =
          (a l ^ 2 + 2 * (a l * ∑ j ∈ Ico (l + 1) K, a j)) + 2 * a l * a K := by
        intro l hl
        have hl' := Finset.mem_range.mp hl
        rw [Finset.sum_Ico_succ_top (by omega)]; ring
      rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.Ico_self, Finset.sum_empty]
      ring
    have h2 : ∑ l ∈ range K, 2 * a l * a K = 2 * (∑ l ∈ range K, a l) * a K := by
      rw [Finset.mul_sum, Finset.sum_mul]
    rw [h1, h2, ← ih, Finset.sum_range_succ]; ring

lemma sum_Ico_telescope (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ j ∈ Ico a b, (f (j + 1) - f j) = f b - f a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ K hK ih => rw [Finset.sum_Ico_succ_top hK, ih]; ring

lemma Bdd.integrable' {f : Ω → ℝ} (hf : Bdd f) (hm : StronglyMeasurable f) : Integrable f P :=
  hf.integrable hm.aestronglyMeasurable

lemma Bdd.congr' {f g : Ω → ℝ} (hf : Bdd f) (h : ∀ ω, f ω = g ω) : Bdd g := by
  obtain ⟨B, hB⟩ := hf; exact ⟨B, fun ω => (h ω) ▸ hB ω⟩

lemma Bdd.of_abs_le {f : Ω → ℝ} {C : ℝ} (h : ∀ ω, |f ω| ≤ C) : Bdd f := ⟨C, h⟩

theorem OrthoIncr.integral_sq_qv_le {Y : ℕ → Ω → ℝ} (hO : OrthoIncr P 𝒢 Y)
    (hY : StronglyAdapted 𝒢 Y) {C : ℝ} (hYC : ∀ l ω, |Y l ω| ≤ C) (K : ℕ) :
    ∫ ω, (∑ l ∈ range K, (Y (l + 1) ω - Y l ω) ^ 2) ^ 2 ∂P ≤
      12 * C ^ 2 * ∫ ω, (Y K ω - Y 0 ω) ^ 2 ∂P := by
  have hYb : ∀ l, Bdd (Y l) := fun l => ⟨C, hYC l⟩
  have hYm : ∀ j, StronglyMeasurable (Y j) := fun j => (hY j).mono (𝒢.le j)
  set d : ℕ → Ω → ℝ := fun l ω => Y (l + 1) ω - Y l ω with hd
  have hdb : ∀ l, Bdd (d l) := fun l => (hYb (l+1)).sub (hYb l)
  have hdm : ∀ l, StronglyMeasurable (d l) := fun l => (hYm (l+1)).sub (hYm l)
  have hdC : ∀ l ω, d l ω ^ 2 ≤ 4 * C ^ 2 := by
    intro l ω
    have h1 := hYC (l+1) ω; have h2 := hYC l ω
    have : |d l ω| ≤ 2 * C := by
      simp only [hd]; exact (abs_sub _ _).trans (by linarith)
    have h0 : 0 ≤ |d l ω| := abs_nonneg _
    nlinarith [sq_abs (d l ω)]
  have hdiffC : ∀ a b ω, (Y a ω - Y b ω) ^ 2 ≤ 4 * C ^ 2 := by
    intro a b ω
    have h1 := hYC a ω; have h2 := hYC b ω
    have : |Y a ω - Y b ω| ≤ 2 * C := (abs_sub _ _).trans (by linarith)
    have h0 : 0 ≤ |Y a ω - Y b ω| := abs_nonneg _
    nlinarith [sq_abs (Y a ω - Y b ω)]
  have hint2 : ∀ l, Integrable (fun ω => d l ω ^ 2) P := fun l =>
    (((hdb l).mul (hdb l)).integrable' ((hdm l).mul (hdm l))).congr
      (ae_of_all _ fun ω => by simp only; ring)

  have hpt : ∀ ω, (∑ l ∈ range K, d l ω ^ 2) ^ 2 =
      ∑ l ∈ range K, (d l ω ^ 2 * d l ω ^ 2 + 2 * (d l ω ^ 2 * ∑ j ∈ Ico (l + 1) K, d j ω ^ 2)) := by
    intro ω; rw [sq_sum_eq_Ico]; congr 1; funext l; ring
  have hintSum : ∀ l, Integrable (fun ω => ∑ j ∈ Ico (l + 1) K, d j ω ^ 2) P := fun l =>
    integrable_finsetSum _ fun j _ => hint2 j
  have hbddSum : ∀ l, Bdd (fun ω => ∑ j ∈ Ico (l + 1) K, d j ω ^ 2) := fun l =>
    Bdd.sum _ fun j _ => (hdb j).mul (hdb j) |>.congr' (fun ω => by ring)
  have hsmSum : ∀ l, StronglyMeasurable (fun ω => ∑ j ∈ Ico (l + 1) K, d j ω ^ 2) := fun l =>
    Finset.stronglyMeasurable_fun_sum _ fun j _ => (hdm j).pow 2
  have hint4 : ∀ l, Integrable (fun ω => d l ω ^ 2 * d l ω ^ 2) P := fun l =>
    (((hdb l).mul (hdb l)).mul ((hdb l).mul (hdb l))).integrable'
      (((hdm l).mul (hdm l)).mul ((hdm l).mul (hdm l))) |>.congr (ae_of_all _ fun ω => by ring)
  have hintX : ∀ l, Integrable (fun ω => d l ω ^ 2 * ∑ j ∈ Ico (l + 1) K, d j ω ^ 2) P :=
    fun l => (((hdb l).mul (hdb l)).mul (hbddSum l)).integrable'
      (((hdm l).mul (hdm l)).mul (hsmSum l)) |>.congr (ae_of_all _ fun ω => by ring)

  have hcross : ∀ l ∈ range K, ∫ ω, d l ω ^ 2 * ∑ j ∈ Ico (l + 1) K, d j ω ^ 2 ∂P ≤
      ∫ ω, 4 * C ^ 2 * d l ω ^ 2 ∂P := by
    intro l hl
    have hlK : l + 1 ≤ K := Finset.mem_range.mp hl
    have hiso := hO.integral_sq_transform_Ico hY hYb (D := fun _ => d l) (l + 1)
      (fun j hj => by
        have : StronglyMeasurable[𝒢 (l+1)] (d l) :=
          (hY (l+1)).sub ((hY l).mono (𝒢.mono (Nat.le_succ l)))
        exact this.mono (𝒢.mono hj))
      (fun _ => hdb l) K hlK
    have e1 : ∀ ω, (∑ j ∈ Ico (l + 1) K, d l ω * (Y (j + 1) ω - Y j ω)) ^ 2 =
        d l ω ^ 2 * (Y K ω - Y (l + 1) ω) ^ 2 := by
      intro ω; rw [← Finset.mul_sum, sum_Ico_telescope (fun j => Y j ω) hlK]; ring
    have e2 : ∀ ω, ∑ j ∈ Ico (l + 1) K, d l ω ^ 2 * (Y (j + 1) ω - Y j ω) ^ 2 =
        d l ω ^ 2 * ∑ j ∈ Ico (l + 1) K, d j ω ^ 2 := by
      intro ω; rw [Finset.mul_sum]
    simp only [e1, e2] at hiso
    rw [← hiso]
    refine integral_mono ?_ ((hint2 l).const_mul _) fun ω => ?_
    · exact (((hdb l).mul (hdb l)).mul (((hYb K).sub (hYb (l+1))).mul
        ((hYb K).sub (hYb (l+1))))).integrable' (((hdm l).mul (hdm l)).mul
        (((hYm K).sub (hYm (l+1))).mul ((hYm K).sub (hYm (l+1))))) |>.congr
        (ae_of_all _ fun ω => by simp only; ring)
    · have := hdiffC K (l+1) ω
      have h0 : 0 ≤ d l ω ^ 2 := sq_nonneg _
      nlinarith
  have hfour : ∀ l, ∫ ω, d l ω ^ 2 * d l ω ^ 2 ∂P ≤ ∫ ω, 4 * C ^ 2 * d l ω ^ 2 ∂P := by
    intro l
    refine integral_mono (hint4 l) ((hint2 l).const_mul _) fun ω => ?_
    have := hdC l ω
    have h0 : 0 ≤ d l ω ^ 2 := sq_nonneg _
    nlinarith

  have hisoOne := hO.integral_sq_transform hY hYb (D := fun _ _ => 1)
    (fun _ => stronglyMeasurable_const) (fun _ => Bdd.const 1) K
  simp only [one_mul, one_pow] at hisoOne
  have e : ∀ ω, ∑ x ∈ range K, (Y (x + 1) ω - Y x ω) = Y K ω - Y 0 ω := fun ω =>
    Finset.sum_range_sub (fun j => Y j ω) K
  simp only [e] at hisoOne
  show ∫ ω, (∑ l ∈ range K, d l ω ^ 2) ^ 2 ∂P ≤ 12 * C ^ 2 * ∫ ω, (Y K ω - Y 0 ω) ^ 2 ∂P
  rw [hisoOne, ← integral_const_mul]
  show _ ≤ ∫ ω, 12 * C ^ 2 * ∑ x ∈ range K, d x ω ^ 2 ∂P
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum _ fun l _ => (hint2 l).const_mul _]
  simp_rw [hpt]
  have hintX2 : ∀ l, Integrable (fun ω => 2 * (d l ω ^ 2 * ∑ j ∈ Ico (l + 1) K, d j ω ^ 2)) P :=
    fun l => (hintX l).const_mul 2
  have hint5 : ∀ l, Integrable (fun ω => d l ω ^ 2 * d l ω ^ 2 +
      2 * (d l ω ^ 2 * ∑ j ∈ Ico (l + 1) K, d j ω ^ 2)) P := fun l => (hint4 l).add (hintX2 l)
  rw [integral_finsetSum _ fun l _ => hint5 l]
  refine Finset.sum_le_sum fun l hl => ?_
  rw [integral_add (hint4 l) (hintX2 l), integral_const_mul, integral_const_mul]
  have h1 := hfour l
  have h2 := hcross l hl
  rw [integral_const_mul] at h1 h2
  linarith

theorem OrthoIncr.maximal_ineq {Y : ℕ → Ω → ℝ} (hO : OrthoIncr P 𝒢 Y)
    (hY : StronglyAdapted 𝒢 Y) (hYb : ∀ l, Bdd (Y l)) (K : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    ENNReal.ofReal (ε ^ 2) * P {ω | ∃ l ≤ K, ε ≤ |Y l ω - Y 0 ω|} ≤
      ENNReal.ofReal (∫ ω, (Y K ω - Y 0 ω) ^ 2 ∂P) := by
  have hYm : ∀ j, StronglyMeasurable (Y j) := fun j => (hY j).mono (𝒢.le j)
  set f : ℕ → Ω → ℝ := fun l ω => (Y l ω - Y 0 ω) ^ 2 with hf
  have hfa : StronglyAdapted 𝒢 f := fun l =>
    ((hY l).sub ((hY 0).mono (𝒢.mono (Nat.zero_le l)))).pow 2
  have hfb : ∀ l, Bdd (f l) := fun l =>
    (((hYb l).sub (hYb 0)).mul ((hYb l).sub (hYb 0))).congr' (fun ω => by simp only [hf]; ring)
  have hfi : ∀ l, Integrable (f l) P := fun l => (hfb l).integrable' ((hfa l).mono (𝒢.le l))
  have hsub : Submartingale f 𝒢 P := by
    refine submartingale_of_setIntegral_le_succ hfa hfi fun l s hs => ?_
    have hsm : MeasurableSet s := 𝒢.le l s hs
    set W : Ω → ℝ := s.indicator (fun ω => 2 * (Y l ω - Y 0 ω)) with hW
    have hWm : StronglyMeasurable[𝒢 l] W :=
      (stronglyMeasurable_const.mul ((hY l).sub ((hY 0).mono (𝒢.mono (Nat.zero_le l))))).indicator hs
    have hWb : Bdd W := by
      obtain ⟨B, hB⟩ := (Bdd.const 2).mul ((hYb l).sub (hYb 0))
      refine ⟨max B 0, fun ω => ?_⟩
      simp only [hW, Set.indicator]
      split_ifs
      · exact (hB ω).trans (le_max_left _ _)
      · simp
    have h0 := hO l W hWm hWb
    have hd2 : Integrable (fun ω => (Y (l+1) ω - Y l ω) ^ 2) P :=
      ((((hYb (l+1)).sub (hYb l)).mul ((hYb (l+1)).sub (hYb l))).integrable'
        (((hYm (l+1)).sub (hYm l)).mul ((hYm (l+1)).sub (hYm l)))).congr
        (ae_of_all _ fun ω => by simp only; ring)
    have hWi : Integrable (fun ω => W ω * (Y (l + 1) ω - Y l ω)) P :=
      (hWb.mul ((hYb (l+1)).sub (hYb l))).integrable'
        ((hWm.mono (𝒢.le l)).mul ((hYm (l+1)).sub (hYm l)))
    have key : ∀ ω, s.indicator (f (l + 1)) ω = s.indicator (f l) ω +
        s.indicator (fun ω => (Y (l+1) ω - Y l ω) ^ 2) ω + W ω * (Y (l + 1) ω - Y l ω) := by
      intro ω
      simp only [hW, hf, Set.indicator]
      split_ifs <;> ring
    rw [← integral_indicator hsm, ← integral_indicator hsm]
    have hA : Integrable (fun ω => s.indicator (f l) ω) P := (hfi l).indicator hsm
    have hB : Integrable (fun ω => s.indicator (fun ω => (Y (l+1) ω - Y l ω) ^ 2) ω) P :=
      hd2.indicator hsm
    have hAB : Integrable (fun ω => s.indicator (f l) ω +
        s.indicator (fun ω => (Y (l+1) ω - Y l ω) ^ 2) ω) P := hA.add hB
    rw [integral_congr_ae (ae_of_all _ key), integral_add hAB hWi, integral_add hA hB, h0]
    have : 0 ≤ ∫ ω, s.indicator (fun ω => (Y (l+1) ω - Y l ω) ^ 2) ω ∂P :=
      integral_nonneg fun ω => Set.indicator_nonneg (fun ω _ => sq_nonneg _) ω
    linarith
  have hnn : 0 ≤ f := fun l ω => sq_nonneg _
  have hmax := MeasureTheory.maximal_ineq hsub hnn (ε := (ε ^ 2).toNNReal) K
  have hsubset : {ω | ∃ l ≤ K, ε ≤ |Y l ω - Y 0 ω|} ⊆
      {ω | (((ε ^ 2).toNNReal : ℝ≥0) : ℝ) ≤
        (range (K + 1)).sup' nonempty_range_add_one fun k => f k ω} := by
    intro ω ⟨l, hl, hle⟩
    simp only [Set.mem_ofPred_eq]
    have hlm : l ∈ range (K + 1) := Finset.mem_range.mpr (by omega)
    refine le_trans ?_ (Finset.le_sup' (fun k => f k ω) hlm)
    simp only [hf]
    rw [Real.coe_toNNReal _ (sq_nonneg ε)]
    have := sq_abs (Y l ω - Y 0 ω)
    nlinarith
  calc ENNReal.ofReal (ε ^ 2) * P {ω | ∃ l ≤ K, ε ≤ |Y l ω - Y 0 ω|}
      ≤ ((ε ^ 2).toNNReal : ℝ≥0∞) * P {ω | (((ε ^ 2).toNNReal : ℝ≥0) : ℝ) ≤
        (range (K + 1)).sup' nonempty_range_add_one fun k => f k ω} := by
        rw [ENNReal.ofReal]; gcongr
    _ ≤ _ := hmax
    _ ≤ ENNReal.ofReal (∫ ω, (Y K ω - Y 0 ω) ^ 2 ∂P) := by
        exact ENNReal.ofReal_le_ofReal (setIntegral_le_integral (hfi K) (ae_of_all _ fun ω => hnn K ω))

end EthierKurtz.ItoAux

end

section

open MeasureTheory Filter Finset
open scoped NNReal ENNReal Topology

namespace EthierKurtz.ItoAux

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

lemma sum_refine (a : ℕ → ℝ) (Y : ℕ → ℝ) (n L : ℕ) (hL : 0 < L) :
    ∑ k ∈ range n, a k * (Y ((k + 1) * L) - Y (k * L)) =
      ∑ l ∈ range (n * L), a (l / L) * (Y (l + 1) - Y l) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, show (n + 1) * L = n * L + L by ring,
      ← Finset.sum_range_add_sum_Ico _ (by omega : n * L ≤ n * L + L)]
    congr 1
    have : ∀ l ∈ Ico (n * L) (n * L + L), a (l / L) * (Y (l + 1) - Y l) =
        a n * (Y (l + 1) - Y l) := by
      intro l hl
      have hl' := Finset.mem_Ico.mp hl
      have : l / L = n := Nat.div_eq_of_lt_le (by linarith [hl'.1]) (by linarith [hl'.2])
      rw [this]
    rw [Finset.sum_congr rfl this, ← Finset.mul_sum, sum_Ico_telescope _ (by omega)]

noncomputable def uSum (H N : ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ range n, H (k * s / n) ω * (N ((k + 1) * s / n) ω - N (k * s / n) ω)

lemma Martingale.integral_mul_sub_eq_zero {P : Measure Ω} [IsFiniteMeasure P]
    {ℱ : Filtration ℝ≥0 m0} {N : ℝ≥0 → Ω → ℝ} (hN : Martingale N ℱ P) {a b : ℝ≥0}
    (hab : a ≤ b) {W : Ω → ℝ} (hW : StronglyMeasurable[ℱ a] W) (hWb : Bdd W) :
    ∫ ω, W ω * (N b ω - N a ω) ∂P = 0 := by
  obtain ⟨B, hB⟩ := hWb
  have hWi : ∀ c, Integrable (fun ω => W ω * N c ω) P := fun c =>
    (hN.integrable c).bdd_mul (hW.mono (ℱ.le a)).aestronglyMeasurable
      (ae_of_all _ fun ω => by simpa [Real.norm_eq_abs] using hB ω)
  have h1 : ∫ ω, W ω * N b ω ∂P = ∫ ω, W ω * N a ω ∂P := by
    rw [← integral_condExp (ℱ.le a) (f := fun ω => W ω * N b ω)]
    refine integral_congr_ae ?_
    have := condExp_mul_of_stronglyMeasurable_left (m := ℱ a) (μ := P) hW (hWi b)
      (hN.integrable b)
    filter_upwards [this, hN.condExp_ae_eq hab] with ω h1 h2
    simp only [Pi.mul_apply] at h1
    change P[W * N b | ℱ a] ω = _
    rw [h1, h2]
  simp_rw [mul_sub]
  rw [integral_sub (hWi b) (hWi a), h1, sub_self]

def gridFiltration (ℱ : Filtration ℝ≥0 m0) (g : ℕ → ℝ≥0) (hg : Monotone g) : Filtration ℕ m0 :=
  ⟨fun l => ℱ (g l), fun _ _ h => ℱ.mono (hg h), fun l => ℱ.le (g l)⟩

lemma gridFiltration_apply (ℱ : Filtration ℝ≥0 m0) (g : ℕ → ℝ≥0) (hg : Monotone g) (l : ℕ) :
    gridFiltration ℱ g hg l = ℱ (g l) := rfl

lemma monotone_grid (s : ℝ≥0) (K : ℕ) : Monotone (fun l : ℕ => (l : ℝ≥0) * s / K) := by
  intro i j h
  simp only
  gcongr

variable {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 m0}

lemma mart_orthoIncr_grid {N : ℝ≥0 → Ω → ℝ} (hN : Martingale N ℱ P)
    (g : ℕ → ℝ≥0) (hg : Monotone g) :
    OrthoIncr P (gridFiltration ℱ g hg) (fun l => N (g l)) := by
  intro l W hW hWb
  exact Martingale.integral_mul_sub_eq_zero hN (hg (Nat.le_succ l)) hW hWb

lemma mart_stronglyAdapted_grid {N : ℝ≥0 → Ω → ℝ} (hN : Martingale N ℱ P)
    (g : ℕ → ℝ≥0) (hg : Monotone g) :
    StronglyAdapted (gridFiltration ℱ g hg) (fun l => N (g l)) := fun l =>
  hN.stronglyAdapted (g l)

lemma grid_coarse_eq (s : ℝ≥0) (n L k : ℕ) (hn : 0 < n) (hL : 0 < L) :
    ((k * L : ℕ) : ℝ≥0) * s / ((n * L : ℕ) : ℝ≥0) = (k : ℝ≥0) * s / n := by
  push_cast
  have hL' : (L : ℝ≥0) ≠ 0 := by exact_mod_cast hL.ne'
  rw [mul_comm (k : ℝ≥0) (L : ℝ≥0), mul_assoc, mul_comm (n : ℝ≥0) (L : ℝ≥0),
    mul_div_mul_left _ _ hL']

theorem uSum_refine_sq_le {N H : ℝ≥0 → Ω → ℝ} (hN : Martingale N ℱ P) {C : ℝ}
    (hNC : ∀ t ω, |N t ω| ≤ C) (hH : StronglyAdapted ℱ H) (hHC : ∀ t ω, |H t ω| ≤ C)
    (s : ℝ≥0) (n L : ℕ) (hn : 0 < n) (hL : 0 < L) (δ : Ω → ℝ) (hδm : StronglyMeasurable δ)
    (hδb : Bdd δ)
    (hδ : ∀ l < n * L, ∀ ω, |H ((l : ℝ≥0) * s / ((n * L : ℕ) : ℝ≥0)) ω -
      H (((l / L : ℕ) : ℝ≥0) * s / n) ω| ≤ δ ω) {lam : ℝ} (hlam : 0 < lam) :
    ∫ ω, (uSum H N s (n * L) ω - uSum H N s n ω) ^ 2 ∂P ≤
      lam / 2 * ∫ ω, δ ω ^ 4 ∂P + 24 * C ^ 4 / lam := by
  set K := n * L with hK
  set g : ℕ → ℝ≥0 := fun l => (l : ℝ≥0) * s / (K : ℝ≥0) with hg
  have hgm : Monotone g := monotone_grid s K
  set 𝒢 := gridFiltration ℱ g hgm
  set Y : ℕ → Ω → ℝ := fun l => N (g l) with hY
  have hO : OrthoIncr P 𝒢 Y := mart_orthoIncr_grid hN g hgm
  have hYa : StronglyAdapted 𝒢 Y := mart_stronglyAdapted_grid hN g hgm
  have hYb : ∀ l, Bdd (Y l) := fun l => ⟨C, fun ω => hNC _ ω⟩
  set D : ℕ → Ω → ℝ := fun l ω => H (g l) ω - H (((l / L : ℕ) : ℝ≥0) * s / n) ω with hD
  have hcoarse : ∀ l, ((l / L : ℕ) : ℝ≥0) * s / n ≤ g l := by
    intro l
    rw [← grid_coarse_eq s n L (l / L) hn hL]
    exact hgm (Nat.div_mul_le_self l L)
  have hDa : StronglyAdapted 𝒢 D := fun l =>
    (hH (g l)).sub ((hH _).mono (ℱ.mono (hcoarse l)))
  have hDb : ∀ l, Bdd (D l) := fun l => ⟨C + C, fun ω =>
    (abs_sub _ _).trans (add_le_add (hHC _ ω) (hHC _ ω))⟩

  have hdiff : ∀ ω, uSum H N s K ω - uSum H N s n ω =
      ∑ l ∈ range K, D l ω * (Y (l + 1) ω - Y l ω) := by
    intro ω
    have h1 : uSum H N s n ω = ∑ k ∈ range n, H ((k : ℝ≥0) * s / n) ω *
        (Y ((k + 1) * L) ω - Y (k * L) ω) := by
      unfold uSum
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [hY, hg]
      rw [grid_coarse_eq s n L (k + 1) hn hL, grid_coarse_eq s n L k hn hL]
      push_cast; ring_nf
    rw [h1, sum_refine (fun k => H ((k : ℝ≥0) * s / n) ω) (fun l => Y l ω) n L hL]
    unfold uSum
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [hD, hY, hg]
    push_cast
    ring
  have hiso := hO.integral_sq_transform hYa hYb hDa hDb K
  simp only [← hdiff] at hiso
  rw [hiso]

  set V : Ω → ℝ := fun ω => ∑ l ∈ range K, (Y (l + 1) ω - Y l ω) ^ 2 with hV
  have hYm : ∀ j, StronglyMeasurable (Y j) := fun j => (hYa j).mono (𝒢.le j)
  have hVm : StronglyMeasurable V :=
    Finset.stronglyMeasurable_fun_sum _ fun l _ => ((hYm (l+1)).sub (hYm l)).pow 2
  have hVb : Bdd V := Bdd.sum _ fun l _ =>
    (((hYb (l+1)).sub (hYb l)).mul ((hYb (l+1)).sub (hYb l))).congr' (fun ω => by ring)
  have hpt : ∀ ω, ∑ l ∈ range K, D l ω ^ 2 * (Y (l + 1) ω - Y l ω) ^ 2 ≤
      lam / 2 * δ ω ^ 4 + 1 / (2 * lam) * V ω ^ 2 := by
    intro ω
    have h1 : ∑ l ∈ range K, D l ω ^ 2 * (Y (l + 1) ω - Y l ω) ^ 2 ≤ δ ω ^ 2 * V ω := by
      rw [hV, Finset.mul_sum]
      refine Finset.sum_le_sum fun l hl => ?_
      have hl' := Finset.mem_range.mp hl
      have := hδ l hl' ω
      have h2 : D l ω ^ 2 ≤ δ ω ^ 2 := by
        have h0 : 0 ≤ |D l ω| := abs_nonneg _
        rw [← sq_abs (D l ω)]
        exact pow_le_pow_left₀ h0 this 2
      exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
    have h3 : δ ω ^ 2 * V ω ≤ lam / 2 * δ ω ^ 4 + 1 / (2 * lam) * V ω ^ 2 := by
      have key : 2 * lam * (δ ω ^ 2 * V ω) ≤
          2 * lam * (lam / 2 * δ ω ^ 4 + 1 / (2 * lam) * V ω ^ 2) := by
        have e : 2 * lam * (lam / 2 * δ ω ^ 4 + 1 / (2 * lam) * V ω ^ 2) =
            lam ^ 2 * δ ω ^ 4 + V ω ^ 2 := by field_simp
        rw [e]; nlinarith [sq_nonneg (lam * δ ω ^ 2 - V ω)]
      exact le_of_mul_le_mul_left key (by positivity)
    linarith
  have hint1 : Integrable (fun ω => ∑ l ∈ range K, D l ω ^ 2 * (Y (l + 1) ω - Y l ω) ^ 2) P := by
    refine integrable_finsetSum _ fun l _ => ?_
    exact (((hDb l).mul (hDb l)).mul (((hYb (l+1)).sub (hYb l)).mul ((hYb (l+1)).sub (hYb l)))
      ).integrable' ((((hDa l).mono (𝒢.le l)).mul ((hDa l).mono (𝒢.le l))).mul
        (((hYm (l+1)).sub (hYm l)).mul ((hYm (l+1)).sub (hYm l)))) |>.congr
        (ae_of_all _ fun ω => by ring)
  have hint4 : Integrable (fun ω => δ ω ^ 4) P :=
    ((hδb.mul hδb).mul (hδb.mul hδb)).integrable' ((hδm.mul hδm).mul (hδm.mul hδm)) |>.congr
      (ae_of_all _ fun ω => by ring)
  have hintV : Integrable (fun ω => V ω ^ 2) P :=
    (hVb.mul hVb).integrable' (hVm.mul hVm) |>.congr (ae_of_all _ fun ω => by ring)
  have hV2 : ∫ ω, V ω ^ 2 ∂P ≤ 48 * C ^ 4 := by
    have h := hO.integral_sq_qv_le hYa (fun l ω => hNC _ ω) K
    have h2 : ∫ ω, (Y K ω - Y 0 ω) ^ 2 ∂P ≤ 4 * C ^ 2 := by
      have : ∀ ω, (Y K ω - Y 0 ω) ^ 2 ≤ 4 * C ^ 2 := by
        intro ω
        have h1 := hNC (g K) ω; have h2 := hNC (g 0) ω
        have : |Y K ω - Y 0 ω| ≤ 2 * C := (abs_sub _ _).trans (by simp only [hY]; linarith)
        nlinarith [sq_abs (Y K ω - Y 0 ω), abs_nonneg (Y K ω - Y 0 ω)]
      calc ∫ ω, (Y K ω - Y 0 ω) ^ 2 ∂P ≤ ∫ ω, 4 * C ^ 2 ∂P :=
            integral_mono_of_nonneg (ae_of_all _ fun ω => sq_nonneg _)
              (integrable_const _) (ae_of_all _ this)
        _ = 4 * C ^ 2 := by simp
    calc ∫ ω, V ω ^ 2 ∂P ≤ 12 * C ^ 2 * ∫ ω, (Y K ω - Y 0 ω) ^ 2 ∂P := h
      _ ≤ 12 * C ^ 2 * (4 * C ^ 2) := by gcongr
      _ = 48 * C ^ 4 := by ring
  calc ∫ ω, ∑ l ∈ range K, D l ω ^ 2 * (Y (l + 1) ω - Y l ω) ^ 2 ∂P
      ≤ ∫ ω, (lam / 2 * δ ω ^ 4 + 1 / (2 * lam) * V ω ^ 2) ∂P :=
        integral_mono hint1 ((hint4.const_mul _).add (hintV.const_mul _)) hpt
    _ = lam / 2 * ∫ ω, δ ω ^ 4 ∂P + 1 / (2 * lam) * ∫ ω, V ω ^ 2 ∂P := by
        rw [integral_add (hint4.const_mul _) (hintV.const_mul _), integral_const_mul,
          integral_const_mul]
    _ ≤ lam / 2 * ∫ ω, δ ω ^ 4 ∂P + 1 / (2 * lam) * (48 * C ^ 4) := by
        gcongr
    _ = lam / 2 * ∫ ω, δ ω ^ 4 ∂P + 24 * C ^ 4 / lam := by
        field_simp; ring

lemma exists_uc {f : ℝ≥0 → ℝ} (hf : Continuous f) (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ u v : ℝ≥0, u ≤ T → v ≤ T → dist u v < δ → |f u - f v| ≤ ε := by
  have huc := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).uniformContinuousOn_of_continuous
    hf.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, h⟩ := huc ε hε
  refine ⟨δ, hδ, fun u v hu hv huv => ?_⟩
  have := h u ⟨zero_le, hu⟩ v ⟨zero_le, hv⟩ huv
  rw [Real.dist_eq] at this
  exact this.le

lemma udct {ι : Type*} (F : ℕ → ι → Ω → ℝ) (hFm : ∀ n i, StronglyMeasurable (F n i)) (B : ℝ)
    (hFb : ∀ n i ω, |F n i ω| ≤ B)
    (hF0 : ∀ ω, ∀ ε > 0, ∃ n0, ∀ n ≥ n0, ∀ i, |F n i ω| ≤ ε) :
    ∀ η > 0, ∃ n0, ∀ n ≥ n0, ∀ i, ∫ ω, |F n i ω| ∂P ≤ η := by
  intro η hη
  by_contra hcon
  push Not at hcon
  choose nj hnj ij hij using hcon
  set G : ℕ → Ω → ℝ := fun j ω => ‖F (nj j) (ij j) ω‖ with hG
  have hlim : ∀ ω, Tendsto (fun j => G j ω) atTop (𝓝 0) := by
    intro ω
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨n0, hn0⟩ := hF0 ω (ε / 2) (by positivity)
    refine ⟨n0, fun j hj => ?_⟩
    have := hn0 (nj j) ((hnj j).trans' hj) (ij j)
    simp only [hG, Real.dist_eq, sub_zero, Real.norm_eq_abs, abs_abs]
    linarith
  have hT := tendsto_integral_of_dominated_convergence (μ := P) (fun _ => B)
    (fun j => (hFm (nj j) (ij j)).norm.aestronglyMeasurable) (integrable_const B)
    (fun j => ae_of_all _ fun ω => by simpa [Real.norm_eq_abs] using hFb (nj j) (ij j) ω)
    (ae_of_all _ hlim)
  simp only [integral_zero, Real.norm_eq_abs] at hT
  have := (hT.eventually (gt_mem_nhds hη)).exists
  obtain ⟨j, hj⟩ := this
  exact absurd (hij j) (not_lt.mpr hj.le)

lemma grid_dist (s : ℝ≥0) (n L l : ℕ) (hn : 0 < n) (hL : 0 < L) :
    dist ((l : ℝ≥0) * s / ((n * L : ℕ) : ℝ≥0)) (((l / L : ℕ) : ℝ≥0) * s / n) ≤ s / n := by
  rw [NNReal.dist_eq]
  have h1 : ((l / L : ℕ) : ℝ) * L ≤ l := by exact_mod_cast Nat.div_mul_le_self l L
  have h2 : (l : ℝ) < ((l / L : ℕ) + 1 : ℝ) * L := by
    have := Nat.lt_div_mul_add (a := l) hL
    exact_mod_cast (by linarith [this] : l < (l / L + 1) * L)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hs : (0 : ℝ) ≤ s := s.2
  push_cast
  set a : ℝ := ((l / L : ℕ) : ℝ)
  have e : (l : ℝ) * s / (n * L) - a * s / n = ((l : ℝ) - a * L) * s / (n * L) := by
    field_simp
  rw [e, abs_of_nonneg (by apply div_nonneg; apply mul_nonneg; linarith; exact hs; positivity)]
  rw [div_le_div_iff₀ (by positivity) hn']
  have : ((l : ℝ) - a * L) * s ≤ L * s := by
    apply mul_le_mul_of_nonneg_right _ hs; nlinarith
  nlinarith

lemma uSum_stronglyMeasurable {H N : ℝ≥0 → Ω → ℝ} (hH : ∀ t, StronglyMeasurable (H t))
    (hN : ∀ t, StronglyMeasurable (N t)) (s : ℝ≥0) (n : ℕ) :
    StronglyMeasurable (uSum H N s n) := by
  unfold uSum
  exact Finset.stronglyMeasurable_fun_sum _ fun k _ => (hH _).mul ((hN _).sub (hN _))

lemma uSum_bdd {H N : ℝ≥0 → Ω → ℝ} {C : ℝ} (hHC : ∀ t ω, |H t ω| ≤ C)
    (hNC : ∀ t ω, |N t ω| ≤ C) (s : ℝ≥0) (n : ℕ) : Bdd (uSum H N s n) := by
  unfold uSum
  exact Bdd.sum _ fun k _ => Bdd.mul (show Bdd (H _) from ⟨C, hHC _⟩)
    (Bdd.sub (show Bdd (N _) from ⟨C, hNC _⟩) (show Bdd (N _) from ⟨C, hNC _⟩))

theorem uSum_refine_small {N H : ℝ≥0 → Ω → ℝ} (hN : Martingale N ℱ P) {C : ℝ}
    (hNC : ∀ t ω, |N t ω| ≤ C) (hH : StronglyAdapted ℱ H) (hHC : ∀ t ω, |H t ω| ≤ C)
    (hHc : ∀ ω, Continuous (fun t => H t ω)) (T : ℝ≥0) :
    ∀ η > 0, ∃ n0, ∀ n ≥ n0, ∀ L, 0 < L → ∀ s ≤ T,
      ∫ ω, (uSum H N s (n * L) ω - uSum H N s n ω) ^ 2 ∂P ≤ η := by
  intro η hη
  have hHm : ∀ t, StronglyMeasurable (H t) := fun t => (hH t).mono (ℱ.le t)

  let ι := {p : ℝ≥0 × ℕ // p.1 ≤ T ∧ 0 < p.2}
  let osc : ℕ → ι → ℕ → Ω → ℝ := fun n i l ω =>
    |H ((l : ℝ≥0) * i.1.1 / ((n * i.1.2 : ℕ) : ℝ≥0)) ω - H (((l / i.1.2 : ℕ) : ℝ≥0) * i.1.1 / n) ω|
  let δ : ℕ → ι → Ω → ℝ := fun n i ω =>
    (range (n * i.1.2 + 1)).sup' nonempty_range_add_one (fun l => osc n i l ω)
  have hδm : ∀ n i, StronglyMeasurable (δ n i) := by
    intro n i
    refine Measurable.stronglyMeasurable ?_
    exact Finset.measurable_range_sup'' fun k _ =>
      (((hHm _).sub (hHm _)).measurable).abs
  have hosc0 : ∀ n i l ω, 0 ≤ osc n i l ω := fun n i l ω => abs_nonneg _
  have hδ0' : ∀ n i ω, 0 ≤ δ n i ω := fun n i ω =>
    (hosc0 n i 0 ω).trans (Finset.le_sup' (fun l => osc n i l ω)
      (Finset.mem_range.mpr (Nat.succ_pos _)))
  have hδb : ∀ n i ω, |δ n i ω| ≤ 2 * C := by
    intro n i ω
    rw [abs_of_nonneg (hδ0' n i ω)]
    refine Finset.sup'_le _ _ fun l _ => ?_
    calc osc n i l ω ≤ |H ((l : ℝ≥0) * i.1.1 / ((n * i.1.2 : ℕ) : ℝ≥0)) ω| +
          |H (((l / i.1.2 : ℕ) : ℝ≥0) * i.1.1 / n) ω| := abs_sub _ _
      _ ≤ C + C := add_le_add (hHC _ ω) (hHC _ ω)
      _ = 2 * C := by ring
  have hδ0 : ∀ ω, ∀ ε > 0, ∃ n0, ∀ n ≥ n0, ∀ i, |δ n i ω| ≤ ε := by
    intro ω ε hε
    obtain ⟨r, hr, hrε⟩ := exists_uc (hHc ω) T hε
    obtain ⟨n0, hn0⟩ := exists_nat_gt ((T : ℝ) / r)
    refine ⟨n0 + 1, fun n hn i => ?_⟩
    have hn1 : 0 < n := by omega
    rw [abs_of_nonneg (hδ0' n i ω)]
    refine Finset.sup'_le _ _ fun l hl => ?_
    have hl' : l ≤ n * i.1.2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    obtain ⟨⟨s, L⟩, hsT, hL⟩ := i
    simp only at hl' ⊢
    apply hrε
    ·
      calc (l : ℝ≥0) * s / ((n * L : ℕ) : ℝ≥0) ≤ ((n * L : ℕ) : ℝ≥0) * s / ((n * L : ℕ) : ℝ≥0) := by
            gcongr
        _ ≤ s := by
            rcases eq_or_ne ((n * L : ℕ) : ℝ≥0) 0 with h | h
            · simp [h]
            · rw [mul_div_assoc, mul_div_cancel₀ _ h]
        _ ≤ T := hsT
    · have hlL : l / L ≤ n := Nat.div_le_of_le_mul (by rw [mul_comm]; exact hl')
      calc ((l / L : ℕ) : ℝ≥0) * s / n ≤ (n : ℝ≥0) * s / n := by gcongr
        _ ≤ s := by
            have : (n : ℝ≥0) ≠ 0 := by exact_mod_cast hn1.ne'
            rw [mul_div_assoc, mul_div_cancel₀ _ this]
        _ ≤ T := hsT
    · refine (grid_dist s n L l hn1 hL).trans_lt ?_
      have hnr : (T : ℝ) / r < n := hn0.trans (by exact_mod_cast (by omega : n0 < n))
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn1
      have h1 := (div_lt_iff₀ hr).mp hnr
      have : (s : ℝ) ≤ T := hsT
      have key : (s : ℝ) / n < r := by rw [div_lt_iff₀ hn']; nlinarith
      exact_mod_cast key

  by_cases hΩ : Nonempty Ω
  swap
  · refine ⟨0, fun n _ L _ s _ => ?_⟩
    have : IsEmpty Ω := not_nonempty_iff.mp hΩ
    simp [integral_of_isEmpty]; linarith
  obtain ⟨ω₀⟩ := hΩ
  have hC : 0 ≤ C := (abs_nonneg _).trans (hHC 0 ω₀)
  set lam : ℝ := 48 * C ^ 4 / η + 1 with hlam
  have hlam0 : 0 < lam := by positivity
  set η' : ℝ := η / (lam * (8 * C ^ 3 + 1)) with hη'
  have hη'0 : 0 < η' := by positivity
  obtain ⟨n0, hn0⟩ := udct (P := P) δ hδm (2 * C) hδb hδ0 η' hη'0
  refine ⟨n0 + 1, fun n hn L hL s hs => ?_⟩
  have hn1 : 0 < n := by omega
  let i : ι := ⟨(s, L), hs, hL⟩
  have hb := uSum_refine_sq_le hN hNC hH hHC s n L hn1 hL (δ n i) (hδm n i)
    ⟨2 * C, hδb n i⟩ (fun l hl ω => Finset.le_sup' (fun l => osc n i l ω)
      (Finset.mem_range.mpr (by show l < n * L + 1; omega))) hlam0
  have hint : ∫ ω, |δ n i ω| ∂P ≤ η' := hn0 n (by omega) i
  have h4 : ∫ ω, δ n i ω ^ 4 ∂P ≤ 8 * C ^ 3 * η' := by
    have hδint : Integrable (δ n i) P := (Bdd.of_abs_le (hδb n i)).integrable' (hδm n i)
    calc ∫ ω, δ n i ω ^ 4 ∂P ≤ ∫ ω, 8 * C ^ 3 * |δ n i ω| ∂P := by
          refine integral_mono ?_ (hδint.abs.const_mul _) fun ω => ?_
          · exact ((Bdd.of_abs_le (hδb n i)).mul (Bdd.of_abs_le (hδb n i)) |>.mul
              ((Bdd.of_abs_le (hδb n i)).mul (Bdd.of_abs_le (hδb n i)))).integrable'
              (((hδm n i).mul (hδm n i)).mul ((hδm n i).mul (hδm n i))) |>.congr
              (ae_of_all _ fun ω => by ring)
          · have h0 := hδ0' n i ω
            have h1 : δ n i ω ≤ 2 * C := (le_abs_self _).trans (hδb n i ω)
            rw [abs_of_nonneg h0]
            have : δ n i ω ^ 3 ≤ (2 * C) ^ 3 := pow_le_pow_left₀ h0 h1 3
            nlinarith [pow_nonneg h0 3]
      _ = 8 * C ^ 3 * ∫ ω, |δ n i ω| ∂P := integral_const_mul _ _
      _ ≤ 8 * C ^ 3 * η' := by gcongr
  have e1 : lam / 2 * (8 * C ^ 3 * η') ≤ η / 2 := by
    rw [hη']
    have : 8 * C ^ 3 / (8 * C ^ 3 + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    calc lam / 2 * (8 * C ^ 3 * (η / (lam * (8 * C ^ 3 + 1))))
        = η / 2 * (8 * C ^ 3 / (8 * C ^ 3 + 1)) := by field_simp
      _ ≤ η / 2 * 1 := by gcongr
      _ = η / 2 := by ring
  have e2 : 24 * C ^ 4 / lam ≤ η / 2 := by
    rw [div_le_iff₀ hlam0, hlam]
    have : η / 2 * (48 * C ^ 4 / η + 1) = 24 * C ^ 4 + η / 2 := by field_simp; ring
    rw [this]; linarith
  calc _ ≤ lam / 2 * ∫ ω, δ n i ω ^ 4 ∂P + 24 * C ^ 4 / lam := hb
    _ ≤ lam / 2 * (8 * C ^ 3 * η') + 24 * C ^ 4 / lam := by gcongr
    _ ≤ η := by linarith

end EthierKurtz.ItoAux

end

section

open MeasureTheory Filter Finset
open scoped NNReal ENNReal Topology

namespace EthierKurtz.ItoAux

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

noncomputable def gSum (H N : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (K : ℕ) (u : ℝ≥0) (ω : Ω) : ℝ :=
  ∑ k ∈ range K, H ((k : ℝ≥0) * T / K) ω *
    (N (min (((k : ℝ≥0) + 1) * T / K) u) ω - N (min ((k : ℝ≥0) * T / K) u) ω)

lemma min_grid (T : ℝ≥0) (K a l : ℕ) :
    min ((a : ℝ≥0) * T / K) ((l : ℝ≥0) * T / K) = ((min a l : ℕ) : ℝ≥0) * T / K := by
  rcases le_total a l with h | h
  · rw [min_eq_left h, min_eq_left (monotone_grid T K h)]
  · rw [min_eq_right h, min_eq_right (monotone_grid T K h)]

lemma gSum_eq_fine (H N : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (K M l : ℕ) (hK : 0 < K) (hM : 0 < M)
    (hl : l ≤ K * M) (ω : Ω) :
    gSum H N T K ((l : ℝ≥0) * T / ((K * M : ℕ) : ℝ≥0)) ω =
      ∑ j ∈ range l, H (((j / M : ℕ) : ℝ≥0) * T / K) ω *
        (N (((j : ℝ≥0) + 1) * T / ((K * M : ℕ) : ℝ≥0)) ω -
          N ((j : ℝ≥0) * T / ((K * M : ℕ) : ℝ≥0)) ω) := by
  set Y : ℕ → ℝ := fun j => N (((min j l : ℕ) : ℝ≥0) * T / ((K * M : ℕ) : ℝ≥0)) ω with hY
  have h1 : gSum H N T K ((l : ℝ≥0) * T / ((K * M : ℕ) : ℝ≥0)) ω =
      ∑ k ∈ range K, H ((k : ℝ≥0) * T / K) ω * (Y ((k + 1) * M) - Y (k * M)) := by
    unfold gSum
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [hY]
    rw [← min_grid, ← min_grid, grid_coarse_eq T K M (k + 1) hK hM, grid_coarse_eq T K M k hK hM]
    push_cast; ring_nf
  rw [h1, sum_refine (fun k => H ((k : ℝ≥0) * T / K) ω) Y K M hM,
    ← Finset.sum_range_add_sum_Ico _ hl]
  have h2 : ∑ j ∈ Ico l (K * M), H (((j / M : ℕ) : ℝ≥0) * T / K) ω * (Y (j + 1) - Y j) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    have hj' := (Finset.mem_Ico.mp hj).1
    simp only [hY, min_eq_right hj', min_eq_right (by omega : l ≤ j + 1), sub_self, mul_zero]
  rw [h2, add_zero]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  simp only [hY, min_eq_left hj'.le, min_eq_left (by omega : j + 1 ≤ l)]
  push_cast; ring_nf

lemma gSum_terminal (H N : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (K : ℕ) (hK : 0 < K) (ω : Ω) :
    gSum H N T K T ω = uSum H N T K ω := by
  have := gSum_eq_fine H N T K 1 K hK one_pos (by omega) ω
  simp only [mul_one, Nat.div_one] at this
  have hK' : (K : ℝ≥0) ≠ 0 := by exact_mod_cast hK.ne'
  rw [mul_div_assoc, mul_div_cancel₀ _ hK'] at this
  rw [this]
  unfold uSum
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast; ring_nf

lemma gSum_grid_point (H N : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (K l : ℕ) (hK : 0 < K) (hl : l ≤ K)
    (hl0 : 0 < l) (ω : Ω) :
    gSum H N T K ((l : ℝ≥0) * T / K) ω = uSum H N ((l : ℝ≥0) * T / K) l ω := by
  have := gSum_eq_fine H N T K 1 l hK one_pos (by omega) ω
  simp only [mul_one, Nat.div_one] at this
  rw [this]
  unfold uSum
  have hl' : (l : ℝ≥0) ≠ 0 := by exact_mod_cast hl0.ne'
  refine Finset.sum_congr rfl fun j _ => ?_
  have e : ∀ a : ℝ≥0, a * ((l : ℝ≥0) * T / K) / l = a * T / K := by
    intro a; field_simp
  rw [e, e]

lemma gSum_continuous {H N : ℝ≥0 → Ω → ℝ} (hNc : ∀ ω, Continuous (fun t => N t ω))
    (T : ℝ≥0) (K : ℕ) (ω : Ω) : Continuous (fun u => gSum H N T K u ω) := by
  unfold gSum
  refine continuous_finsetSum _ fun k _ => continuous_const.mul ?_
  exact ((hNc ω).comp (continuous_const.min continuous_id)).sub
    ((hNc ω).comp (continuous_const.min continuous_id))

lemma grid_le (T : ℝ≥0) (K k : ℕ) (hk : k ≤ K) : (k : ℝ≥0) * T / K ≤ T := by
  rcases Nat.eq_zero_or_pos K with h | h
  · subst h; simp
  · have hK : (K : ℝ≥0) ≠ 0 := by exact_mod_cast h.ne'
    calc (k : ℝ≥0) * T / K ≤ (K : ℝ≥0) * T / K := by gcongr
      _ = T := by rw [mul_div_assoc, mul_div_cancel₀ _ hK]

lemma gSum_of_le {H N : ℝ≥0 → Ω → ℝ} (T : ℝ≥0) (K : ℕ) {u : ℝ≥0} (hu : T ≤ u) (ω : Ω) :
    gSum H N T K u ω = gSum H N T K T ω := by
  unfold gSum
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' := Finset.mem_range.mp hk
  have h1 : ((k : ℝ≥0) + 1) * T / K ≤ T := by exact_mod_cast grid_le T K (k + 1) hk'
  have h2 : (k : ℝ≥0) * T / K ≤ T := grid_le T K k hk'.le
  rw [min_eq_left (h1.trans hu), min_eq_left (h2.trans hu), min_eq_left h1, min_eq_left h2]

lemma gSum_zero {H N : ℝ≥0 → Ω → ℝ} (T : ℝ≥0) (K : ℕ) (ω : Ω) : gSum H N T K 0 ω = 0 := by
  unfold gSum; simp

lemma uSum_zero_time {H N : ℝ≥0 → Ω → ℝ} (n : ℕ) (ω : Ω) : uSum H N 0 n ω = 0 := by
  unfold uSum; simp

lemma uSum_continuous_time {H N : ℝ≥0 → Ω → ℝ} (hHc : ∀ ω, Continuous (fun t => H t ω))
    (hNc : ∀ ω, Continuous (fun t => N t ω)) (n : ℕ) (ω : Ω) :
    Continuous (fun s => uSum H N s n ω) := by
  unfold uSum
  refine continuous_finsetSum _ fun k _ => ?_
  have c1 : Continuous (fun s : ℝ≥0 => (k : ℝ≥0) * s / n) :=
    (continuous_const.mul continuous_id).div_const _
  have c2 : Continuous (fun s : ℝ≥0 => ((k : ℝ≥0) + 1) * s / n) :=
    (continuous_const.mul continuous_id).div_const _
  exact ((hHc ω).comp c1).mul (((hNc ω).comp c2).sub ((hNc ω).comp c1))

lemma gSum_stronglyMeasurable {ℱ : Filtration ℝ≥0 m0} {H N : ℝ≥0 → Ω → ℝ}
    (hH : StronglyAdapted ℱ H) (hN : StronglyAdapted ℱ N) (T : ℝ≥0) (K : ℕ) (u : ℝ≥0) :
    StronglyMeasurable[ℱ u] (gSum H N T K u) := by
  unfold gSum
  refine Finset.stronglyMeasurable_fun_sum _ fun k _ => ?_
  by_cases hk : (k : ℝ≥0) * T / K ≤ u
  · refine ((hH _).mono (ℱ.mono hk)).mul (((hN _).mono (ℱ.mono (min_le_right _ _))).sub
      ((hN _).mono (ℱ.mono (min_le_right _ _))))
  · push Not at hk
    have h1 : min ((k : ℝ≥0) * T / K) u = u := min_eq_right hk.le
    have h2 : min (((k : ℝ≥0) + 1) * T / K) u = u := by
      apply min_eq_right
      refine hk.le.trans ?_
      gcongr
      exact le_add_of_nonneg_right zero_le_one
    have : (fun ω => H ((k : ℝ≥0) * T / K) ω *
        (N (min (((k : ℝ≥0) + 1) * T / K) u) ω - N (min ((k : ℝ≥0) * T / K) u) ω)) =
        fun _ => 0 := by
      funext ω; rw [h1, h2, sub_self, mul_zero]
    rw [this]; exact stronglyMeasurable_const

lemma dyadic_approx (T s : ℝ≥0) (hT : 0 < T) (hs : s ≤ T) :
    ∃ l : ℕ → ℕ, (∀ j, l j ≤ 2 ^ j) ∧
      Tendsto (fun j => ((l j : ℕ) : ℝ≥0) * T / ((2 ^ j : ℕ) : ℝ≥0)) atTop (𝓝 s) := by
  refine ⟨fun j => ⌊(2 ^ j : ℝ≥0) * s / T⌋₊, fun j => ?_, ?_⟩
  · apply Nat.floor_le_of_le
    calc (2 ^ j : ℝ≥0) * s / T ≤ (2 ^ j : ℝ≥0) * T / T := by gcongr
      _ = 2 ^ j := by rw [mul_div_assoc, div_self hT.ne', mul_one]
      _ = ((2 ^ j : ℕ) : ℝ≥0) := by push_cast; rfl
  · rw [← NNReal.tendsto_coe]
    have hT' : (0 : ℝ) < T := hT

    have hup : ∀ j, (((⌊(2 ^ j : ℝ≥0) * s / T⌋₊ : ℕ) : ℝ≥0) * T / ((2 ^ j : ℕ) : ℝ≥0) : ℝ) ≤ s := by
      intro j
      have h2 : (0 : ℝ) < 2 ^ j := by positivity
      push_cast
      rw [div_le_iff₀ h2]
      have := Nat.floor_le (a := (2 ^ j : ℝ≥0) * s / T) (by positivity)
      have h' : ((⌊(2 ^ j : ℝ≥0) * s / T⌋₊ : ℝ≥0) : ℝ) ≤ (2 ^ j : ℝ) * s / T := by
        exact_mod_cast this
      push_cast at h'
      rw [le_div_iff₀ hT'] at h'
      linarith
    have hlo : ∀ j, (s : ℝ) - T / 2 ^ j ≤
        (((⌊(2 ^ j : ℝ≥0) * s / T⌋₊ : ℕ) : ℝ≥0) * T / ((2 ^ j : ℕ) : ℝ≥0) : ℝ) := by
      intro j
      have h2 : (0 : ℝ) < 2 ^ j := by positivity
      have := Nat.lt_floor_add_one ((2 ^ j : ℝ≥0) * s / T)
      have h' : (2 ^ j : ℝ) * s / T < ((⌊(2 ^ j : ℝ≥0) * s / T⌋₊ : ℝ≥0) : ℝ) + 1 := by
        exact_mod_cast this
      push_cast at h' ⊢
      rw [div_lt_iff₀ hT'] at h'
      rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ h2]
      nlinarith
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds hlo hup
    have : Tendsto (fun j : ℕ => (T : ℝ) / 2 ^ j) atTop (𝓝 0) := by
      have := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)
      simpa [div_eq_mul_inv, inv_pow] using this.const_mul (T : ℝ)
    simpa using tendsto_const_nhds.sub this

lemma OrthoIncr.transform {P : Measure Ω} {𝒢 : Filtration ℕ m0} {Y : ℕ → Ω → ℝ}
    (hO : OrthoIncr P 𝒢 Y) {D : ℕ → Ω → ℝ} (hD : StronglyAdapted 𝒢 D) (hDb : ∀ l, Bdd (D l)) :
    OrthoIncr P 𝒢 (fun l ω => ∑ j ∈ range l, D j ω * (Y (j + 1) ω - Y j ω)) := by
  intro l W hW hWb
  have : ∀ ω, W ω * (∑ j ∈ range (l + 1), D j ω * (Y (j + 1) ω - Y j ω) -
      ∑ j ∈ range l, D j ω * (Y (j + 1) ω - Y j ω)) = (W ω * D l ω) * (Y (l + 1) ω - Y l ω) := by
    intro ω; rw [Finset.sum_range_succ]; ring
  simp only [this]
  exact hO l _ (hW.mul (hD l)) (hWb.mul (hDb l))

lemma stronglyAdapted_transform {𝒢 : Filtration ℕ m0} {Y D : ℕ → Ω → ℝ}
    (hY : StronglyAdapted 𝒢 Y) (hD : StronglyAdapted 𝒢 D) :
    StronglyAdapted 𝒢 (fun l ω => ∑ j ∈ range l, D j ω * (Y (j + 1) ω - Y j ω)) := by
  intro l
  refine Finset.stronglyMeasurable_fun_sum _ fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  exact ((hD j).mono (𝒢.mono (by omega))).mul (((hY (j+1)).mono (𝒢.mono (by omega))).sub
    ((hY j).mono (𝒢.mono (by omega))))

lemma pow_two_mul_sub (a m : ℕ) (ha : a ≤ m) : 2 ^ a * 2 ^ (m - a) = 2 ^ m := by
  rw [← pow_add, Nat.add_sub_cancel' ha]

variable {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 m0}

theorem gSum_diff_maximal {N H : ℝ≥0 → Ω → ℝ} (hN : Martingale N ℱ P) {C : ℝ}
    (hNC : ∀ t ω, |N t ω| ≤ C) (hH : StronglyAdapted ℱ H) (hHC : ∀ t ω, |H t ω| ≤ C)
    (T : ℝ≥0) (a b m : ℕ) (ha : a ≤ m) (hb : b ≤ m) {ε : ℝ} (hε : 0 ≤ ε) :
    ENNReal.ofReal (ε ^ 2) * P {ω | ∃ l : ℕ, l ≤ 2 ^ m ∧ ε ≤
      |gSum H N T (2 ^ a) ((l : ℝ≥0) * T / ((2 ^ m : ℕ) : ℝ≥0)) ω -
        gSum H N T (2 ^ b) ((l : ℝ≥0) * T / ((2 ^ m : ℕ) : ℝ≥0)) ω|} ≤
      ENNReal.ofReal (∫ ω, (uSum H N T (2 ^ a) ω - uSum H N T (2 ^ b) ω) ^ 2 ∂P) := by
  set K : ℕ := 2 ^ m with hK
  set g : ℕ → ℝ≥0 := fun l => (l : ℝ≥0) * T / (K : ℝ≥0) with hg
  have hgm : Monotone g := monotone_grid T K
  set 𝒢 := gridFiltration ℱ g hgm
  set Y : ℕ → Ω → ℝ := fun l => N (g l) with hY
  have hO : OrthoIncr P 𝒢 Y := mart_orthoIncr_grid hN g hgm
  have hYa : StronglyAdapted 𝒢 Y := mart_stronglyAdapted_grid hN g hgm
  have hYb : ∀ l, Bdd (Y l) := fun l => ⟨C, fun ω => hNC _ ω⟩
  set Ma : ℕ := 2 ^ (m - a)
  set Mb : ℕ := 2 ^ (m - b)
  have hKa : 2 ^ a * Ma = K := pow_two_mul_sub a m ha
  have hKb : 2 ^ b * Mb = K := pow_two_mul_sub b m hb
  set D : ℕ → Ω → ℝ := fun j ω => H (((j / Ma : ℕ) : ℝ≥0) * T / ((2 ^ a : ℕ) : ℝ≥0)) ω -
    H (((j / Mb : ℕ) : ℝ≥0) * T / ((2 ^ b : ℕ) : ℝ≥0)) ω with hD
  have hcoarse : ∀ (c : ℕ) (Mc : ℕ), 0 < Mc → 2 ^ c * Mc = K → ∀ j,
      ((j / Mc : ℕ) : ℝ≥0) * T / ((2 ^ c : ℕ) : ℝ≥0) ≤ g j := by
    intro c Mc hMc hc j
    have := grid_coarse_eq T (2 ^ c) Mc (j / Mc) (by positivity) hMc
    rw [hc] at this
    rw [← this]
    exact hgm (Nat.div_mul_le_self j Mc)
  have hDa : StronglyAdapted 𝒢 D := fun j =>
    ((hH _).mono (ℱ.mono (hcoarse a Ma (by positivity) hKa j))).sub
      ((hH _).mono (ℱ.mono (hcoarse b Mb (by positivity) hKb j)))
  have hDb : ∀ j, Bdd (D j) := fun j => ⟨C + C, fun ω =>
    (abs_sub _ _).trans (add_le_add (hHC _ ω) (hHC _ ω))⟩
  set Z : ℕ → Ω → ℝ := fun l ω => ∑ j ∈ range l, D j ω * (Y (j + 1) ω - Y j ω) with hZ
  have hZO : OrthoIncr P 𝒢 Z := hO.transform hDa hDb
  have hZa : StronglyAdapted 𝒢 Z := stronglyAdapted_transform hYa hDa
  have hZb : ∀ l, Bdd (Z l) := fun l => Bdd.sum _ fun j _ => (hDb j).mul ((hYb (j+1)).sub (hYb j))

  have hrep : ∀ l ≤ K, ∀ ω, Z l ω = gSum H N T (2 ^ a) ((l : ℝ≥0) * T / (K : ℝ≥0)) ω -
      gSum H N T (2 ^ b) ((l : ℝ≥0) * T / (K : ℝ≥0)) ω := by
    intro l hl ω
    have e1 := gSum_eq_fine H N T (2 ^ a) Ma l (by positivity) (by positivity) (by omega) ω
    have e2 := gSum_eq_fine H N T (2 ^ b) Mb l (by positivity) (by positivity) (by omega) ω
    rw [hKa] at e1; rw [hKb] at e2
    rw [e1, e2, hZ, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hD, hY, hg]
    push_cast
    ring
  have hmax := hZO.maximal_ineq hZa hZb K hε
  have hZ0 : ∀ ω, Z 0 ω = 0 := fun ω => by simp [hZ]
  have hZK : ∀ ω, Z K ω = uSum H N T (2 ^ a) ω - uSum H N T (2 ^ b) ω := by
    intro ω
    rw [hrep K le_rfl ω]
    have hK0 : (K : ℝ≥0) ≠ 0 := by positivity
    rw [mul_div_assoc, mul_div_cancel₀ _ hK0, gSum_terminal _ _ _ _ (by positivity),
      gSum_terminal _ _ _ _ (by positivity)]
  simp only [hZ0, sub_zero, hZK] at hmax
  refine le_trans (le_of_eq ?_) hmax
  congr 2
  ext ω
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨l, hl, h⟩; exact ⟨l, hl, by rw [hrep l hl ω]; exact h⟩
  · rintro ⟨l, hl, h⟩; exact ⟨l, hl, by rw [← hrep l hl ω]; exact h⟩

end EthierKurtz.ItoAux

end

section

open MeasureTheory Filter Finset
open scoped NNReal ENNReal Topology

namespace EthierKurtz.ItoAux

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

lemma fatou_sq {P : Measure Ω} {X : ℕ → Ω → ℝ} {Y : Ω → ℝ} (hX : ∀ j, Measurable (X j))
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun j => X j ω) atTop (𝓝 (Y ω))) {η : ℝ≥0∞}
    (hb : ∀ᶠ j in atTop, ∫⁻ ω, ENNReal.ofReal (X j ω ^ 2) ∂P ≤ η) :
    ∫⁻ ω, ENNReal.ofReal (Y ω ^ 2) ∂P ≤ η := by
  have h1 : ∫⁻ ω, ENNReal.ofReal (Y ω ^ 2) ∂P =
      ∫⁻ ω, liminf (fun j => ENNReal.ofReal (X j ω ^ 2)) atTop ∂P := by
    refine lintegral_congr_ae ?_
    filter_upwards [hlim] with ω hω
    have : Tendsto (fun j => ENNReal.ofReal (X j ω ^ 2)) atTop (𝓝 (ENNReal.ofReal (Y ω ^ 2))) :=
      (ENNReal.continuous_ofReal.tendsto _).comp ((continuous_pow 2).continuousAt.tendsto.comp hω)
    exact this.liminf_eq.symm
  rw [h1]
  refine (lintegral_liminf_le' fun j => ((hX j).pow_const 2).ennreal_ofReal.aemeasurable).trans ?_
  exact liminf_le_of_frequently_le' (hb.frequently)

lemma continuous_limit_of_geom {f : ℕ → ℝ≥0 → ℝ} (hf : ∀ k, Continuous (f k)) (k0 : ℕ)
    (hd : ∀ k ≥ k0, ∀ u, |f k u - f (k + 1) u| ≤ (1 / 2 : ℝ) ^ k) :
    ∃ g : ℝ≥0 → ℝ, Continuous g ∧ ∀ u, Tendsto (fun k => f k u) atTop (𝓝 (g u)) := by
  have hbound : ∀ k ≥ k0, ∀ j ≥ k, ∀ u,
      |f k u - f j u| ≤ 2 * (1 / 2 : ℝ) ^ k - 2 * (1 / 2 : ℝ) ^ j := by
    intro k hk j hj u
    induction j, hj using Nat.le_induction with
    | base => simp
    | succ j hkj ih =>
      have h1 := hd j (hk.trans hkj) u
      calc |f k u - f (j + 1) u| ≤ |f k u - f j u| + |f j u - f (j + 1) u| := abs_sub_le _ _ _
        _ ≤ (2 * (1 / 2 : ℝ) ^ k - 2 * (1 / 2 : ℝ) ^ j) + (1 / 2 : ℝ) ^ j := add_le_add ih h1
        _ = 2 * (1 / 2 : ℝ) ^ k - 2 * (1 / 2 : ℝ) ^ (j + 1) := by ring
  have hbound' : ∀ k ≥ k0, ∀ j ≥ k, ∀ u, |f k u - f j u| ≤ 2 * (1 / 2 : ℝ) ^ k := by
    intro k hk j hj u
    have := hbound k hk j hj u
    have : 0 ≤ 2 * (1 / 2 : ℝ) ^ j := by positivity
    linarith
  have hsmall : ∀ ε > 0, ∃ k1 ≥ k0, 2 * (1 / 2 : ℝ) ^ k1 < ε := by
    intro ε hε
    obtain ⟨k1, hk1⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < ε / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨max k1 k0, le_max_right _ _, ?_⟩
    have : (1 / 2 : ℝ) ^ max k1 k0 ≤ (1 / 2 : ℝ) ^ k1 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_left _ _)
    linarith
  have hcauchy : ∀ u, CauchySeq (fun k => f k u) := by
    intro u
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨k1, hk1, hk1ε⟩ := hsmall ε hε
    refine ⟨k1, fun j hj => ?_⟩
    rw [Real.dist_eq, abs_sub_comm]
    exact (hbound' k1 hk1 j hj u).trans_lt hk1ε
  choose g hg using fun u => cauchySeq_tendsto_of_complete (hcauchy u)
  have hunif : ∀ k ≥ k0, ∀ u, |f k u - g u| ≤ 2 * (1 / 2 : ℝ) ^ k := by
    intro k hk u
    have hT : Tendsto (fun j => |f k u - f j u|) atTop (𝓝 (|f k u - g u|)) :=
      ((continuous_abs.comp (continuous_const.sub continuous_id)).tendsto _).comp (hg u)
    exact le_of_tendsto hT (eventually_atTop.mpr ⟨k, fun j hj => hbound' k hk j hj u⟩)
  refine ⟨g, ?_, hg⟩
  have hTU : TendstoUniformly f g atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    obtain ⟨k1, hk1, hk1ε⟩ := hsmall ε hε
    refine eventually_atTop.mpr ⟨k1, fun k hk u => ?_⟩
    rw [Real.dist_eq, abs_sub_comm]
    have : 2 * (1 / 2 : ℝ) ^ k ≤ 2 * (1 / 2 : ℝ) ^ k1 := by
      have := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) hk
      linarith
    exact (hunif k (hk1.trans hk) u).trans_lt (this.trans_lt hk1ε)
  exact hTU.continuous (Eventually.of_forall hf).frequently

end EthierKurtz.ItoAux

end

section

open MeasureTheory Filter Finset
open scoped NNReal ENNReal Topology

namespace EthierKurtz.ItoAux

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 m0}

theorem uSum_cauchy {N H : ℝ≥0 → Ω → ℝ} (hN : Martingale N ℱ P) {C : ℝ}
    (hNC : ∀ t ω, |N t ω| ≤ C) (hH : StronglyAdapted ℱ H) (hHC : ∀ t ω, |H t ω| ≤ C)
    (hHc : ∀ ω, Continuous (fun t => H t ω)) (T : ℝ≥0) :
    ∀ η > 0, ∃ n0, ∀ n ≥ n0, ∀ m ≥ n0, ∀ s ≤ T,
      ∫ ω, (uSum H N s n ω - uSum H N s m ω) ^ 2 ∂P ≤ η := by
  intro η hη
  obtain ⟨n0, hn0⟩ := uSum_refine_small hN hNC hH hHC hHc T (η / 4) (by positivity)
  refine ⟨max n0 1, fun n hn m hm s hs => ?_⟩
  have hn1 : 0 < n := by omega
  have hm1 : 0 < m := by omega
  have h1 := hn0 n (le_of_max_le_left hn) m hm1 s hs
  have h2 := hn0 m (le_of_max_le_left hm) n hn1 s hs
  rw [mul_comm m n] at h2
  have hHm : ∀ t, StronglyMeasurable (H t) := fun t => (hH t).mono (ℱ.le t)
  have hNm : ∀ t, StronglyMeasurable (N t) := fun t => (hN.stronglyAdapted t).mono (ℱ.le t)
  have hint : ∀ a b : ℕ, Integrable (fun ω => (uSum H N s a ω - uSum H N s b ω) ^ 2) P := by
    intro a b
    have hb := (uSum_bdd hHC hNC s a).sub (uSum_bdd hHC hNC s b)
    exact ((hb.mul hb).integrable' (((uSum_stronglyMeasurable hHm hNm s a).sub
      (uSum_stronglyMeasurable hHm hNm s b)).mul ((uSum_stronglyMeasurable hHm hNm s a).sub
      (uSum_stronglyMeasurable hHm hNm s b)))).congr (ae_of_all _ fun ω => by ring)
  calc ∫ ω, (uSum H N s n ω - uSum H N s m ω) ^ 2 ∂P
      ≤ ∫ ω, (2 * (uSum H N s (n * m) ω - uSum H N s n ω) ^ 2 +
          2 * (uSum H N s (n * m) ω - uSum H N s m ω) ^ 2) ∂P := by
        refine integral_mono (hint n m) (((hint _ _).const_mul 2).add ((hint _ _).const_mul 2))
          fun ω => ?_
        nlinarith [sq_nonneg (uSum H N s (n * m) ω - uSum H N s n ω +
          (uSum H N s (n * m) ω - uSum H N s m ω))]
    _ = 2 * ∫ ω, (uSum H N s (n * m) ω - uSum H N s n ω) ^ 2 ∂P +
          2 * ∫ ω, (uSum H N s (n * m) ω - uSum H N s m ω) ^ 2 ∂P := by
        rw [integral_add ((hint _ _).const_mul 2) ((hint _ _).const_mul 2), integral_const_mul,
          integral_const_mul]
    _ ≤ 2 * (η / 4) + 2 * (η / 4) := by gcongr
    _ ≤ η := by linarith

lemma ennreal_le_of_mul_le {x y : ℝ} (hx : 0 < x) {p : ℝ≥0∞}
    (h : ENNReal.ofReal x * p ≤ ENNReal.ofReal y) : p ≤ ENNReal.ofReal (y / x) := by
  have hx' : ENNReal.ofReal x ≠ 0 := by simp [hx]
  have hx'' : ENNReal.ofReal x ≠ ⊤ := ENNReal.ofReal_ne_top
  calc p = (ENNReal.ofReal x)⁻¹ * (ENNReal.ofReal x * p) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hx' hx'', one_mul]
    _ ≤ (ENNReal.ofReal x)⁻¹ * ENNReal.ofReal y := by gcongr
    _ = ENNReal.ofReal (y / x) := by
        rw [ENNReal.ofReal_div_of_pos hx, div_eq_mul_inv, mul_comm]

lemma lintegral_sq_le_of_integral {f : Ω → ℝ} (hf : Integrable (fun ω => f ω ^ 2) P) {η : ℝ}
    (h : ∫ ω, f ω ^ 2 ∂P ≤ η) : ∫⁻ ω, ENNReal.ofReal (f ω ^ 2) ∂P ≤ ENNReal.ofReal η := by
  rw [← ofReal_integral_eq_lintegral_ofReal hf (ae_of_all _ fun ω => sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal h

lemma dyadic_cast (T : ℝ≥0) (l p k : ℕ) (hpk : p ≤ k) :
    ((l * 2 ^ (k - p) : ℕ) : ℝ≥0) * T / ((2 ^ k : ℕ) : ℝ≥0) =
      (l : ℝ≥0) * T / ((2 ^ p : ℕ) : ℝ≥0) := by
  have e : (2 : ℝ≥0) ^ k = 2 ^ p * 2 ^ (k - p) := by rw [← pow_add, Nat.add_sub_cancel' hpk]
  push_cast
  rw [e]
  have h1 : (2 : ℝ≥0) ^ (k - p) ≠ 0 := by positivity
  have h2 : (2 : ℝ≥0) ^ p ≠ 0 := by positivity
  field_simp

theorem exists_cont_integral_bdd
    (hcomplete : ∀ s : Set Ω, MeasurableSet s → P s = 0 → MeasurableSet[ℱ 0] s)
    {N H : ℝ≥0 → Ω → ℝ} (hN : Martingale N ℱ P) {C : ℝ}
    (hNC : ∀ t ω, |N t ω| ≤ C) (hNc : ∀ ω, Continuous (fun t => N t ω))
    (hH : StronglyAdapted ℱ H) (hHC : ∀ t ω, |H t ω| ≤ C)
    (hHc : ∀ ω, Continuous (fun t => H t ω)) (T : ℝ≥0) (hT : 0 < T) :
    ∃ J : ℝ≥0 → Ω → ℝ, (∀ ω, Continuous (fun t => J t ω)) ∧ StronglyAdapted ℱ J ∧
      ∀ η > 0, ∃ n0, ∀ n ≥ n0, ∀ s ≤ T,
        ∫⁻ ω, ENNReal.ofReal ((uSum H N s n ω - J s ω) ^ 2) ∂P ≤ ENNReal.ofReal η := by
  classical
  have hcau := uSum_cauchy hN hNC hH hHC hHc T
  have hHm : ∀ t, StronglyMeasurable (H t) := fun t => (hH t).mono (ℱ.le t)
  have hNa : StronglyAdapted ℱ N := hN.stronglyAdapted
  have hNm : ∀ t, StronglyMeasurable (N t) := fun t => (hNa t).mono (ℱ.le t)
  choose n0 hn0 using fun k : ℕ => hcau ((1 / 8 : ℝ) ^ k) (by positivity)
  set Nk : ℕ → ℕ := fun k => (range (k + 1)).sup n0 + k with hNk
  have hNk_mono : StrictMono Nk := by
    refine strictMono_nat_of_lt_succ fun k => ?_
    simp only [hNk]
    have : (range (k + 1)).sup n0 ≤ (range (k + 1 + 1)).sup n0 :=
      Finset.sup_mono (Finset.range_subset_range.mpr (by omega))
    omega
  have hNk_ge : ∀ k, n0 k ≤ 2 ^ Nk k := by
    intro k
    have h1 : n0 k ≤ (range (k + 1)).sup n0 := Finset.le_sup (Finset.mem_range.mpr (by omega))
    have h2 : Nk k < 2 ^ Nk k := Nat.lt_two_pow_self
    simp only [hNk] at h2 ⊢
    omega
  have hNk_ge' : ∀ k, k ≤ Nk k := fun k => by simp only [hNk]; omega
  set I : ℕ → ℝ≥0 → Ω → ℝ := fun k => gSum H N T (2 ^ Nk k) with hI

  set d : ℕ → ℕ → ℝ≥0 := fun m l => (l : ℝ≥0) * T / ((2 ^ m : ℕ) : ℝ≥0) with hd
  set A : ℕ → ℕ → Set Ω := fun k m => {ω | ∃ l : ℕ, l ≤ 2 ^ m ∧
    (1 / 2 : ℝ) ^ k ≤ |I k (d m l) ω - I (k + 1) (d m l) ω|} with hA
  set B : ℕ → Set Ω := fun k => ⋃ m, A k m with hB
  have hImeas : ∀ k u, StronglyMeasurable (I k u) := fun k u =>
    (gSum_stronglyMeasurable hH hNa T _ u).mono (ℱ.le u)
  have hAmeas : ∀ k m, MeasurableSet (A k m) := by
    intro k m
    have : A k m = ⋃ l ∈ {l : ℕ | l ≤ 2 ^ m}, {ω | (1 / 2 : ℝ) ^ k ≤
        |I k (d m l) ω - I (k + 1) (d m l) ω|} := by
      ext ω; simp [hA]
    rw [this]
    refine MeasurableSet.biUnion (Set.to_countable _) fun l _ => ?_
    exact measurableSet_le measurable_const
      (((hImeas k _).sub (hImeas (k+1) _)).measurable.abs)
  have hBmeas : ∀ k, MeasurableSet (B k) := fun k => MeasurableSet.iUnion (hAmeas k)
  have hAmono : ∀ k, Monotone (A k) := by
    intro k
    refine monotone_nat_of_le_succ fun m => ?_
    rintro ω ⟨l, hl, h⟩
    refine ⟨2 * l, by rw [pow_succ]; omega, ?_⟩
    have : d (m + 1) (2 * l) = d m l := by
      simp only [hd]; push_cast; rw [pow_succ]
      have : (2 : ℝ≥0) ^ m ≠ 0 := by positivity
      field_simp
    rw [this]; exact h
  have hAbound : ∀ k m, Nk (k + 1) ≤ m → P (A k m) ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ k) := by
    intro k m hm
    have hk1 : Nk k ≤ m := (hNk_mono.monotone (Nat.le_succ k)).trans hm
    have hmax := gSum_diff_maximal hN hNC hH hHC T (Nk k) (Nk (k + 1)) m hk1 hm
      (ε := (1 / 2 : ℝ) ^ k) (by positivity)
    have hint := hn0 k (2 ^ Nk k) (hNk_ge k) (2 ^ Nk (k + 1))
      ((hNk_ge k).trans (Nat.pow_le_pow_right (by norm_num) (hNk_mono.monotone (Nat.le_succ k))))
      T le_rfl
    have h2 : P (A k m) ≤ ENNReal.ofReal ((1 / 8 : ℝ) ^ k / ((1 / 2 : ℝ) ^ k) ^ 2) := by
      refine ennreal_le_of_mul_le (by positivity) (hmax.trans ?_)
      exact ENNReal.ofReal_le_ofReal hint
    refine h2.trans (le_of_eq ?_)
    congr 1
    rw [div_eq_iff (by positivity), ← pow_mul, ← pow_add,
      show (1 / 8 : ℝ) = (1 / 2) ^ 3 by norm_num, ← pow_mul]
    congr 1; ring
  have hBbound : ∀ k, P (B k) ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ k) := by
    intro k
    rw [hB, (hAmono k).measure_iUnion]
    refine iSup_le fun m => ?_
    exact (measure_mono ((hAmono k) (le_max_left m (Nk (k + 1))))).trans
      (hAbound k _ (le_max_right _ _))
  have hsum : ∑' k, P (B k) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ k) ?_
      (ENNReal.tsum_le_tsum fun k => ?_)
    · rw [ENNReal.tsum_geometric]
      rw [ENNReal.one_sub_inv_two, inv_inv]; exact ENNReal.ofNat_ne_top
    · refine (hBbound k).trans (le_of_eq ?_)
      rw [ENNReal.ofReal_pow (by norm_num), one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
      simp
  have hBC : P (limsup B atTop) = 0 := measure_limsup_atTop_eq_zero hsum
  set G : Set Ω := (limsup B atTop)ᶜ with hG
  have hLmeas : MeasurableSet (limsup B atTop) := MeasurableSet.measurableSet_limsup hBmeas
  have hG0 : MeasurableSet[ℱ 0] G := (hcomplete _ hLmeas hBC).compl
  have hGae : ∀ᵐ ω ∂P, ω ∈ G := by
    rw [ae_iff]
    have : {a | ¬ a ∈ G} = limsup B atTop := by ext; simp [hG]
    rw [this, hBC]

  have hcontI : ∀ k ω, Continuous (fun u => I k u ω) := fun k ω => gSum_continuous hNc T _ ω
  have hgeom : ∀ ω ∈ G, ∃ k0, ∀ k ≥ k0, ∀ u, |I k u ω - I (k + 1) u ω| ≤ (1 / 2 : ℝ) ^ k := by
    intro ω hω
    have hnf : ¬ ∃ᶠ k in atTop, ω ∈ B k := by
      intro hfreq; exact hω (mem_limsup_iff_frequently_mem.mpr hfreq)
    rw [not_frequently, eventually_atTop] at hnf
    obtain ⟨k0, hk0⟩ := hnf
    refine ⟨k0, fun k hk u => ?_⟩
    have hdy : ∀ m l, l ≤ 2 ^ m → |I k (d m l) ω - I (k + 1) (d m l) ω| ≤ (1 / 2 : ℝ) ^ k := by
      intro m l hl
      by_contra hcon
      push Not at hcon
      exact hk0 k hk (Set.mem_iUnion.mpr ⟨m, l, hl, hcon.le⟩)

    have hT' : ∀ v, T ≤ v → ∀ j, I j v ω = I j T ω := fun v hv j => gSum_of_le T _ hv ω
    have key : ∀ v ≤ T, |I k v ω - I (k + 1) v ω| ≤ (1 / 2 : ℝ) ^ k := by
      intro v hv
      obtain ⟨l, hl, hlim⟩ := dyadic_approx T v hT hv
      have hc : Continuous (fun u => |I k u ω - I (k + 1) u ω|) :=
        ((hcontI k ω).sub (hcontI (k+1) ω)).abs
      exact le_of_tendsto ((hc.tendsto v).comp hlim)
        (Eventually.of_forall fun j => hdy j (l j) (hl j))
    rcases le_total u T with h | h
    · exact key u h
    · rw [hT' u h k, hT' u h (k + 1)]; exact key T le_rfl

  set J : ℝ≥0 → Ω → ℝ := fun u ω => if ω ∈ G then limUnder atTop (fun k => I k u ω) else 0
    with hJ
  have hJlim : ∀ ω ∈ G, ∀ u, Tendsto (fun k => I k u ω) atTop (𝓝 (J u ω)) := by
    intro ω hω u
    obtain ⟨k0, hk0⟩ := hgeom ω hω
    obtain ⟨g, -, hg⟩ := continuous_limit_of_geom (fun k => hcontI k ω) k0
      (fun k hk u => hk0 k hk u)
    simp only [hJ, if_pos hω]
    rw [(hg u).limUnder_eq]; exact hg u
  have hJcont : ∀ ω, Continuous (fun t => J t ω) := by
    intro ω
    by_cases hω : ω ∈ G
    · obtain ⟨k0, hk0⟩ := hgeom ω hω
      obtain ⟨g, hgc, hg⟩ := continuous_limit_of_geom (fun k => hcontI k ω) k0
        (fun k hk u => hk0 k hk u)
      have : (fun t => J t ω) = g := funext fun u => tendsto_nhds_unique (hJlim ω hω u) (hg u)
      rw [this]; exact hgc
    · simp only [hJ, if_neg hω]; exact continuous_const
  have hJadapt : StronglyAdapted ℱ J := by
    intro u
    have hconv : Tendsto (fun k => G.indicator (I k u)) atTop (𝓝 (J u)) := by
      rw [tendsto_pi_nhds]; intro ω
      by_cases hω : ω ∈ G
      · simp only [Set.indicator_of_mem hω]; exact hJlim ω hω u
      · simp only [Set.indicator_of_notMem hω, hJ, if_neg hω]; exact tendsto_const_nhds
    exact stronglyMeasurable_of_tendsto _ (fun k =>
      (gSum_stronglyMeasurable hH hNa T _ u).indicator (ℱ.mono (show (0:ℝ≥0) ≤ u from zero_le) _ hG0)) hconv
  refine ⟨J, hJcont, hJadapt, fun η hη => ?_⟩
  obtain ⟨n1, hn1⟩ := hcau η hη
  refine ⟨n1, fun n hn s hs => ?_⟩
  have hJm : ∀ u, Measurable (J u) := fun u => ((hJadapt u).mono (ℱ.le u)).measurable
  have huSm : ∀ s n, Measurable (uSum H N s n) := fun s n =>
    (uSum_stronglyMeasurable hHm hNm s n).measurable
  have hsqint : ∀ s a b, Integrable (fun ω => (uSum H N s a ω - uSum H N s b ω) ^ 2) P := by
    intro s a b
    have hb := (uSum_bdd hHC hNC s a).sub (uSum_bdd hHC hNC s b)
    exact ((hb.mul hb).integrable' (((uSum_stronglyMeasurable hHm hNm s a).sub
      (uSum_stronglyMeasurable hHm hNm s b)).mul ((uSum_stronglyMeasurable hHm hNm s a).sub
      (uSum_stronglyMeasurable hHm hNm s b)))).congr (ae_of_all _ fun ω => by ring)
  have hdyadic : ∀ p l, l ≤ 2 ^ p →
      ∫⁻ ω, ENNReal.ofReal ((uSum H N (d p l) n ω - J (d p l) ω) ^ 2) ∂P ≤ ENNReal.ofReal η := by
    intro p l hl
    rcases Nat.eq_zero_or_pos l with hl0 | hl0
    · have h0 : d p l = 0 := by simp [hd, hl0]
      have hJ0 : ∀ ω, J 0 ω = 0 := by
        intro ω
        by_cases hω : ω ∈ G
        · have h := hJlim ω hω 0
          simp only [hI, gSum_zero] at h
          exact (tendsto_nhds_unique h tendsto_const_nhds)
        · simp [hJ, hω]
      simp [h0, uSum_zero_time, hJ0]
    · refine fatou_sq (X := fun k ω => uSum H N (d p l) n ω - I k (d p l) ω)
        (fun k => (huSm _ _).sub (hImeas k _).measurable) ?_ ?_
      · filter_upwards [hGae] with ω hω
        exact tendsto_const_nhds.sub (hJlim ω hω _)
      · rw [eventually_atTop]
        refine ⟨p + n1, fun k hk => ?_⟩
        have hpk : p ≤ Nk k := (by omega : p ≤ k).trans (hNk_ge' k)
        have hm : n1 ≤ l * 2 ^ (Nk k - p) := by
          have h1 : Nk k - p < 2 ^ (Nk k - p) := Nat.lt_two_pow_self
          have h2 : k ≤ Nk k := hNk_ge' k
          have h3 : 2 ^ (Nk k - p) ≤ l * 2 ^ (Nk k - p) := Nat.le_mul_of_pos_left _ hl0
          omega
        have hpt : ∀ ω, I k (d p l) ω = uSum H N (d p l) (l * 2 ^ (Nk k - p)) ω := by
          intro ω
          simp only [hI, hd]
          rw [← dyadic_cast T l p (Nk k) hpk]
          rw [gSum_grid_point H N T (2 ^ Nk k) (l * 2 ^ (Nk k - p)) (by positivity)
            (by rw [← pow_two_mul_sub p (Nk k) hpk]; exact Nat.mul_le_mul_right _ hl)
            (by positivity) ω]
        simp only [hpt]
        exact lintegral_sq_le_of_integral (hsqint _ _ _)
          (hn1 n hn _ hm _ (grid_le T _ l (by exact_mod_cast hl)))
  obtain ⟨l, hl, hlim⟩ := dyadic_approx T s hT hs
  refine fatou_sq (X := fun j ω => uSum H N (d j (l j)) n ω - J (d j (l j)) ω)
    (fun j => (huSm _ _).sub (hJm _)) (ae_of_all _ fun ω => ?_)
    (Eventually.of_forall fun j => hdyadic j (l j) (hl j))
  exact (((uSum_continuous_time hHc hNc n ω).tendsto s).comp hlim).sub
    (((hJcont ω).tendsto s).comp hlim)

end EthierKurtz.ItoAux

end

section

open MeasureTheory Filter Finset
open scoped NNReal ENNReal Topology

namespace EthierKurtz.ItoAux

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

@[simp] lemma untopA_coe' (a : ℝ≥0) : ((a : WithTop ℝ≥0)).untopA = a :=
  WithTop.untopD_coe (Classical.arbitrary ℝ≥0) a

noncomputable def hitTime (Z : ℝ≥0 → Ω → ℝ) (c : ℝ) (ω : Ω) : WithTop ℝ≥0 := by
  classical
  exact if ∃ t, c ≤ Z t ω then ((sInf {t | c ≤ Z t ω} : ℝ≥0) : WithTop ℝ≥0) else ⊤

lemma hitTime_le_iff {Z : ℝ≥0 → Ω → ℝ} (hZ : ∀ ω, Continuous (fun t => Z t ω)) (c : ℝ)
    (ω : Ω) (t : ℝ≥0) : hitTime Z c ω ≤ t ↔ ∃ u ≤ t, c ≤ Z u ω := by
  classical
  unfold hitTime
  split_ifs with h
  · have hS : IsClosed {u | c ≤ Z u ω} := isClosed_le continuous_const (hZ ω)
    have hmem : sInf {u | c ≤ Z u ω} ∈ {u | c ≤ Z u ω} :=
      hS.csInf_mem h (OrderBot.bddBelow {u | c ≤ Z u ω})
    rw [WithTop.coe_le_coe]
    constructor
    · intro hle; exact ⟨_, hle, hmem⟩
    · rintro ⟨u, hu, hcu⟩
      exact (csInf_le (OrderBot.bddBelow {u | c ≤ Z u ω}) (show u ∈ {u | c ≤ Z u ω} from hcu)).trans hu
  · simp only [top_le_iff, WithTop.coe_ne_top, false_iff]
    rintro ⟨u, -, hu⟩; exact h ⟨u, hu⟩

lemma lt_of_lt_hitTime {Z : ℝ≥0 → Ω → ℝ} (hZ : ∀ ω, Continuous (fun t => Z t ω)) {c : ℝ}
    {ω : Ω} {t : ℝ≥0} (ht : (t : WithTop ℝ≥0) < hitTime Z c ω) : Z t ω < c := by
  by_contra h
  push Not at h
  exact absurd ((hitTime_le_iff hZ c ω t).mpr ⟨t, le_rfl, h⟩) (not_le.mpr ht)

lemma le_of_le_hitTime {Z : ℝ≥0 → Ω → ℝ} (hZ : ∀ ω, Continuous (fun t => Z t ω)) {c : ℝ}
    {ω : Ω} {t : ℝ≥0} (ht : (t : WithTop ℝ≥0) ≤ hitTime Z c ω) (h0 : Z 0 ω ≤ c) :
    Z t ω ≤ c := by
  rcases (ht.lt_or_eq) with h | h
  · exact (lt_of_lt_hitTime hZ h).le
  ·
    rcases eq_or_ne t 0 with ht0 | ht0
    · rw [ht0]; exact h0
    · have hlim : Tendsto (fun s : ℝ≥0 => Z s ω) (𝓝[<] t) (𝓝 (Z t ω)) :=
        ((hZ ω).tendsto t).mono_left nhdsWithin_le_nhds
      have hne : (𝓝[<] t).NeBot := by
        rw [← pos_iff_ne_zero] at ht0
        exact nhdsLT_neBot_of_exists_lt ⟨0, ht0⟩
      refine le_of_tendsto hlim ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact (lt_of_lt_hitTime hZ (by rw [← h]; exact_mod_cast hs)).le

theorem isStoppingTime_hitTime {ℱ : Filtration ℝ≥0 m0} {Z : ℝ≥0 → Ω → ℝ}
    (hZa : StronglyAdapted ℱ Z) (hZ : ∀ ω, Continuous (fun t => Z t ω)) (c : ℝ) :
    IsStoppingTime ℱ (hitTime Z c) := by
  intro t

  let D : {r : ℚ // 0 ≤ r ∧ r ≤ 1} → ℝ≥0 := fun r => t * Real.toNNReal (r.1 : ℝ)
  have hD : ∀ r, D r ≤ t := by
    intro r
    have : Real.toNNReal (r.1 : ℝ) ≤ 1 := Real.toNNReal_le_one.mpr (by exact_mod_cast r.2.2)
    exact mul_le_of_le_one_right bot_le this
  have hset : {ω | hitTime Z c ω ≤ t} =
      ⋂ j : ℕ, ⋃ r, {ω | c - 1 / ((j : ℝ) + 1) < Z (D r) ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion]
    rw [hitTime_le_iff hZ c ω t]
    constructor
    · rintro ⟨u, hu, hcu⟩ j
      have hε : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity

      rcases eq_or_ne t 0 with ht | ht
      · refine ⟨⟨0, le_rfl, zero_le_one⟩, ?_⟩
        have : u = 0 := le_antisymm (ht ▸ hu) bot_le
        simp only [D, ht, zero_mul]
        rw [this] at hcu; linarith
      · have hcont : Continuous (fun x : ℝ => Z (t * Real.toNNReal x) ω) :=
          (hZ ω).comp (continuous_const.mul continuous_real_toNNReal)
        set x0 : ℝ := (u : ℝ) / t
        have hx0 : t * Real.toNNReal x0 = u := by
          have htpos : (0 : ℝ) < t := by positivity
          apply NNReal.eq
          rw [NNReal.coe_mul, Real.coe_toNNReal', max_eq_left (show 0 ≤ x0 from div_nonneg u.2 t.2)]
          simp only [x0]
          field_simp
        have hx01 : x0 ∈ Set.Icc (0 : ℝ) 1 := by
          refine ⟨div_nonneg u.2 t.2, ?_⟩
          rw [div_le_one (by positivity)]; exact_mod_cast hu

        have hU : {x : ℝ | c - 1 / ((j : ℝ) + 1) < Z (t * Real.toNNReal x) ω} ∈ 𝓝 x0 := by
          apply (isOpen_lt continuous_const hcont).mem_nhds
          simp only [Set.mem_ofPred_eq, hx0]; linarith

        have hcl : x0 ∈ closure ((fun q : ℚ => (q : ℝ)) '' {q : ℚ | 0 ≤ q ∧ q ≤ 1}) := by
          have : (fun q : ℚ => (q : ℝ)) '' {q : ℚ | 0 ≤ q ∧ q ≤ 1} =
              Set.range ((↑) : ℚ → ℝ) ∩ Set.Icc 0 1 := by
            ext y; constructor
            · rintro ⟨q, hq, rfl⟩
              exact ⟨⟨q, rfl⟩, show (0:ℝ) ≤ (q:ℝ) by exact_mod_cast hq.1,
                show (q:ℝ) ≤ 1 by exact_mod_cast hq.2⟩
            · rintro ⟨⟨q, rfl⟩, h1, h2⟩
              exact ⟨q, (⟨by exact_mod_cast h1, by exact_mod_cast h2⟩ : 0 ≤ q ∧ q ≤ 1), rfl⟩
          rw [this]
          have h1 : Set.Ioo (0:ℝ) 1 ⊆ closure (Set.range ((↑) : ℚ → ℝ) ∩ Set.Icc 0 1) :=
            fun y hy => closure_mono (fun z (hz : z ∈ Set.Ioo (0:ℝ) 1 ∩ Set.range ((↑) : ℚ → ℝ)) =>
              (⟨hz.2, Set.Ioo_subset_Icc_self hz.1⟩ : z ∈ Set.range ((↑) : ℚ → ℝ) ∩ Set.Icc 0 1))
              (Rat.denseRange_cast.open_subset_closure_inter isOpen_Ioo hy)
          have h2 : Set.Icc (0:ℝ) 1 ⊆ closure (Set.range ((↑) : ℚ → ℝ) ∩ Set.Icc 0 1) := by
            intro y hy
            rw [← closure_Ioo (zero_ne_one' ℝ)] at hy
            exact closure_minimal h1 isClosed_closure hy
          exact h2 hx01
        obtain ⟨y, hyU, ⟨q, hq, rfl⟩⟩ := mem_closure_iff_nhds.mp hcl _ hU
        refine ⟨⟨q, hq⟩, ?_⟩
        exact hyU
    · intro h

      obtain ⟨u, hu, humax⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).exists_isMaxOn
        (Set.nonempty_Icc.mpr bot_le) (hZ ω).continuousOn
      refine ⟨u, hu.2, ?_⟩
      by_contra hlt
      push Not at hlt
      obtain ⟨j, hj⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
      obtain ⟨r, hr⟩ := h j
      have := humax ⟨bot_le, hD r⟩
      simp only [Set.mem_ofPred_eq] at this
      linarith
  rw [hset]
  refine MeasurableSet.iInter fun j => MeasurableSet.iUnion fun r => ?_
  exact measurableSet_lt measurable_const (((hZa (D r)).mono (ℱ.mono (hD r))).measurable)

end EthierKurtz.ItoAux

end

section

open MeasureTheory Filter Finset
open scoped NNReal ENNReal Topology

namespace EthierKurtz.ItoAux

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

noncomputable def dyUp (m : ℕ) (σ : Ω → WithTop ℝ≥0) : Ω → WithTop ℝ≥0 := fun ω =>
  (σ ω).map (fun x => ((⌈(2 : ℝ≥0) ^ m * x⌉₊ : ℕ) : ℝ≥0) / 2 ^ m)

lemma dyUp_coe (m : ℕ) (σ : Ω → WithTop ℝ≥0) (ω : Ω) (x : ℝ≥0) (h : σ ω = x) :
    dyUp m σ ω = (((⌈(2 : ℝ≥0) ^ m * x⌉₊ : ℕ) : ℝ≥0) / 2 ^ m : ℝ≥0) := by
  simp only [dyUp, h]; rfl

lemma dyUp_top (m : ℕ) (σ : Ω → WithTop ℝ≥0) (ω : Ω) (h : σ ω = ⊤) : dyUp m σ ω = ⊤ := by
  simp [dyUp, h]

lemma le_ceil_div (m : ℕ) (x : ℝ≥0) : x ≤ ((⌈(2 : ℝ≥0) ^ m * x⌉₊ : ℕ) : ℝ≥0) / 2 ^ m := by
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact Nat.le_ceil _

lemma ceil_div_le (m : ℕ) (x : ℝ≥0) :
    ((⌈(2 : ℝ≥0) ^ m * x⌉₊ : ℕ) : ℝ≥0) / 2 ^ m ≤ x + 1 / 2 ^ m := by
  rw [div_le_iff₀ (by positivity), add_mul, one_div, inv_mul_cancel₀ (by positivity), mul_comm]
  exact (Nat.ceil_lt_add_one (by positivity)).le

lemma le_dyUp (m : ℕ) (σ : Ω → WithTop ℝ≥0) (ω : Ω) : σ ω ≤ dyUp m σ ω := by
  cases h : σ ω with
  | top => rw [dyUp_top m σ ω h]
  | coe x => rw [dyUp_coe m σ ω x h]; exact_mod_cast le_ceil_div m x

lemma ceil_div_le_iff (m : ℕ) (x t : ℝ≥0) :
    ((⌈(2 : ℝ≥0) ^ m * x⌉₊ : ℕ) : ℝ≥0) / 2 ^ m ≤ t ↔
      x ≤ ((⌊(2 : ℝ≥0) ^ m * t⌋₊ : ℕ) : ℝ≥0) / 2 ^ m := by
  have h2 : (0 : ℝ≥0) < 2 ^ m := by positivity
  rw [div_le_iff₀ h2, le_div_iff₀ h2, mul_comm t, mul_comm x]
  constructor
  · intro h
    have h1 : ⌈(2 : ℝ≥0) ^ m * x⌉₊ ≤ ⌊(2 : ℝ≥0) ^ m * t⌋₊ := Nat.le_floor h
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  · intro h
    have h1 : ⌈(2 : ℝ≥0) ^ m * x⌉₊ ≤ ⌊(2 : ℝ≥0) ^ m * t⌋₊ := Nat.ceil_le.mpr h
    exact (by exact_mod_cast h1 : (⌈(2 : ℝ≥0) ^ m * x⌉₊ : ℝ≥0) ≤ ⌊(2 : ℝ≥0) ^ m * t⌋₊).trans
      (Nat.floor_le (by positivity))

lemma floor_div_le (m : ℕ) (t : ℝ≥0) : ((⌊(2 : ℝ≥0) ^ m * t⌋₊ : ℕ) : ℝ≥0) / 2 ^ m ≤ t := by
  rw [div_le_iff₀ (by positivity), mul_comm]
  exact Nat.floor_le (by positivity)

lemma isStoppingTime_dyUp {ℱ : Filtration ℝ≥0 m0} {σ : Ω → WithTop ℝ≥0}
    (hσ : IsStoppingTime ℱ σ) (m : ℕ) : IsStoppingTime ℱ (dyUp m σ) := by
  intro t
  have : {ω | dyUp m σ ω ≤ t} =
      {ω | σ ω ≤ (((⌊(2 : ℝ≥0) ^ m * t⌋₊ : ℕ) : ℝ≥0) / 2 ^ m : ℝ≥0)} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    cases h : σ ω with
    | top =>
      rw [dyUp_top m σ ω h]
      constructor <;> intro hh <;> exact absurd (top_le_iff.mp hh) WithTop.coe_ne_top.symm.symm
    | coe x =>
      rw [dyUp_coe m σ ω x h, WithTop.coe_le_coe, WithTop.coe_le_coe]
      exact ceil_div_le_iff m x t
  rw [this]
  exact ℱ.mono (floor_div_le m t) _ (hσ _)

lemma countable_range_dyUp (m : ℕ) (σ : Ω → WithTop ℝ≥0) : (Set.range (dyUp m σ)).Countable := by
  refine ((Set.countable_range (fun n : ℕ => ((n : ℝ≥0) / 2 ^ m : ℝ≥0))).image
    (fun x : ℝ≥0 => (x : WithTop ℝ≥0))).union (Set.countable_singleton ⊤) |>.mono ?_
  rintro _ ⟨ω, rfl⟩
  cases h : σ ω with
  | top => right; exact dyUp_top m σ ω h
  | coe x => left; exact ⟨_, ⟨_, rfl⟩, (dyUp_coe m σ ω x h).symm⟩

lemma tendsto_dyUp (σ : Ω → WithTop ℝ≥0) (ω : Ω) (x : ℝ≥0) (h : σ ω = x) :
    Tendsto (fun m => (dyUp m σ ω).untopA) atTop (𝓝 x) := by
  have e : ∀ m, (dyUp m σ ω).untopA = ((⌈(2 : ℝ≥0) ^ m * x⌉₊ : ℕ) : ℝ≥0) / 2 ^ m := by
    intro m; rw [dyUp_coe m σ ω x h]; exact WithTop.untopD_coe _ _
  simp_rw [e]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (le_ceil_div · x)
    (ceil_div_le · x)
  have : Tendsto (fun m : ℕ => (1 : ℝ≥0) / 2 ^ m) atTop (𝓝 0) := by
    simp only [one_div, ← inv_pow]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
  simpa using tendsto_const_nhds.add this

variable {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℝ≥0 m0}

@[simp] lemma untopA_coe_nn (a : ℝ≥0) : ((a : WithTop ℝ≥0)).untopA = a :=
  WithTop.untopD_coe _ a

lemma untopA_min_coe (y c : ℝ≥0) :
    (min (y : WithTop ℝ≥0) (c : WithTop ℝ≥0)).untopA = min y c := by
  rw [← WithTop.coe_min, untopA_coe_nn]

lemma stoppedValue_dyUp_L1 {Y : ℝ≥0 → Ω → ℝ} (hY : Martingale Y ℱ P)
    (hYc : ∀ ω, Continuous (fun t => Y t ω)) {σ : Ω → WithTop ℝ≥0}
    (hσ : IsStoppingTime ℱ σ) (c : ℝ≥0) :
    Integrable (stoppedProcess Y σ c) P ∧
      ∀ A : Set Ω, Tendsto (fun m => ∫ ω in A,
        stoppedValue Y (fun ω => min (dyUp m σ ω) (c : WithTop ℝ≥0)) ω ∂P) atTop
          (𝓝 (∫ ω in A, stoppedProcess Y σ c ω ∂P)) := by
  set τ : ℕ → Ω → WithTop ℝ≥0 := fun m ω => min (dyUp m σ ω) (c : WithTop ℝ≥0) with hτ
  have hτst : ∀ m, IsStoppingTime ℱ (τ m) := fun m => (isStoppingTime_dyUp hσ m).min_const c
  have hτle : ∀ m ω, τ m ω ≤ c := fun m ω => min_le_right _ _
  have hτcount : ∀ m, (Set.range (τ m)).Countable := by
    intro m
    refine ((countable_range_dyUp m σ).image (fun x => min x (c : WithTop ℝ≥0))).mono ?_
    rintro _ ⟨ω, rfl⟩; exact ⟨dyUp m σ ω, ⟨ω, rfl⟩, rfl⟩
  set f : ℕ → Ω → ℝ := fun m => stoppedValue Y (τ m) with hf
  set g : Ω → ℝ := stoppedProcess Y σ c with hg
  have hcond : ∀ m, f m =ᵐ[P] P[Y c | (hτst m).measurableSpace] := fun m =>
    hY.stoppedValue_ae_eq_condExp_of_le_const_of_countable_range (hτst m) (hτle m) (hτcount m)
  have hUI : UniformIntegrable f 1 P :=
    ((hY.integrable c).uniformIntegrable_condExp (fun m => (hτst m).measurableSpace_le)).ae_eq
      (fun m => (hcond m).symm)
  have hlim : ∀ ω, Tendsto (fun m => f m ω) atTop (𝓝 (g ω)) := by
    intro ω
    simp only [hf, hg, stoppedValue, stoppedProcess, hτ]
    cases h : σ ω with
    | top =>
      simp only [dyUp_top _ σ ω h, min_eq_right le_top]
      rw [min_eq_left le_top]
      exact tendsto_const_nhds
    | coe x =>
      have h1 := tendsto_dyUp σ ω x h
      have e : ∀ m, (min (dyUp m σ ω) (c : WithTop ℝ≥0)).untopA =
          min ((dyUp m σ ω).untopA) c := by
        intro m; rw [dyUp_coe m σ ω x h, untopA_min_coe, untopA_coe_nn]
      have h2 : Tendsto (fun m => (min (dyUp m σ ω) (c : WithTop ℝ≥0)).untopA) atTop
          (𝓝 (min x c)) := by
        simp_rw [e]; exact h1.min tendsto_const_nhds
      rw [min_comm, untopA_min_coe]
      exact ((hYc ω).tendsto _).comp h2
  have hfm : ∀ m, AEStronglyMeasurable (f m) P := fun m => hUI.1 m
  have hgmem : MemLp g 1 P := hUI.memLp_of_tendstoInMeasure
    (tendstoInMeasure_of_tendsto_ae hfm (ae_of_all _ hlim))
  have hL1 := tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top hfm hgmem hUI.2.1
    (ae_of_all _ hlim)
  refine ⟨memLp_one_iff_integrable.mp hgmem, fun A => ?_⟩
  refine tendsto_setIntegral_of_L1 g hgmem.1 (Eventually.of_forall fun m =>
    memLp_one_iff_integrable.mp (hUI.memLp m)) ?_ A
  simp_rw [← eLpNorm_one_eq_lintegral_enorm]
  exact hL1

lemma integrable_stoppedValue_cr {Y : ℝ≥0 → Ω → ℝ} (hY : Martingale Y ℱ P)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) {n : ℝ≥0} (hτle : ∀ ω, τ ω ≤ n)
    (hc : (Set.range τ).Countable) : Integrable (stoppedValue Y τ) P :=
  integrable_condExp.congr
    (hY.stoppedValue_ae_eq_condExp_of_le_const_of_countable_range hτ hτle hc).symm

lemma setIntegral_stoppedValue_eq {Y : ℝ≥0 → Ω → ℝ} (hY : Martingale Y ℱ P)
    {ρ : Ω → WithTop ℝ≥0} (hρ : IsStoppingTime ℱ ρ) {a b : ℝ≥0} (haρ : ∀ ω, (a : WithTop ℝ≥0) ≤ ρ ω)
    (hρb : ∀ ω, ρ ω ≤ b) (hc : (Set.range ρ).Countable) {A : Set Ω}
    (hA : MeasurableSet[ℱ a] A) :
    ∫ ω in A, stoppedValue Y ρ ω ∂P = ∫ ω in A, Y a ω ∂P := by
  have hconst : IsStoppingTime ℱ (fun _ : Ω => (a : WithTop ℝ≥0)) := isStoppingTime_const ℱ a
  have h := hY.stoppedValue_ae_eq_condExp_of_le_of_countable_range hρ hconst haρ hρb hc
    (by
      refine (Set.countable_singleton (a : WithTop ℝ≥0)).mono ?_
      rintro _ ⟨ω, rfl⟩; rfl)
  rw [IsStoppingTime.measurableSpace_const] at h
  have hint := integrable_stoppedValue_cr hY hρ hρb hc
  rw [← setIntegral_condExp (ℱ.le a) hint hA]
  refine setIntegral_congr_ae (ℱ.le a A hA) ?_
  filter_upwards [h] with ω hω _
  rw [← hω]; rfl

theorem martingale_stoppedProcess_of_continuous {Y : ℝ≥0 → Ω → ℝ} (hY : Martingale Y ℱ P)
    (hYc : ∀ ω, Continuous (fun t => Y t ω)) {σ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime ℱ σ) :
    Martingale (stoppedProcess Y σ) ℱ P := by
  have hadapt : StronglyAdapted ℱ (stoppedProcess Y σ) :=
    (hY.stronglyAdapted.isStronglyProgressive_of_continuous hYc).stronglyAdapted_stoppedProcess hσ
  refine ⟨hadapt, fun a b hab => ?_⟩
  obtain ⟨hib, hlimb⟩ := stoppedValue_dyUp_L1 hY hYc hσ b
  obtain ⟨hia, hlima⟩ := stoppedValue_dyUp_L1 hY hYc hσ a
  have key : ∀ A, MeasurableSet[ℱ a] A →
      ∫ ω in A, stoppedProcess Y σ b ω ∂P = ∫ ω in A, stoppedProcess Y σ a ω ∂P := by
    intro A hA
    have heq : ∀ m, ∫ ω in A, stoppedValue Y (fun ω => min (dyUp m σ ω) (b : WithTop ℝ≥0)) ω ∂P =
        ∫ ω in A, stoppedValue Y (fun ω => min (dyUp m σ ω) (a : WithTop ℝ≥0)) ω ∂P := by
      intro m
      have hd := isStoppingTime_dyUp hσ m
      have hdc := countable_range_dyUp m σ
      set τb : Ω → WithTop ℝ≥0 := fun ω => min (dyUp m σ ω) (b : WithTop ℝ≥0)
      set τa : Ω → WithTop ℝ≥0 := fun ω => min (dyUp m σ ω) (a : WithTop ℝ≥0)
      set ρ : Ω → WithTop ℝ≥0 := fun ω => max (τb ω) (a : WithTop ℝ≥0)
      have hτb : IsStoppingTime ℱ τb := hd.min_const b
      have hτa : IsStoppingTime ℱ τa := hd.min_const a
      have hρ : IsStoppingTime ℱ ρ := hτb.max_const a
      have hcnt : ∀ c : ℝ≥0, (Set.range (fun ω => min (dyUp m σ ω) (c : WithTop ℝ≥0))).Countable :=
        fun c => (hdc.image (fun x => min x (c : WithTop ℝ≥0))).mono (by
          rintro _ ⟨ω, rfl⟩; exact ⟨dyUp m σ ω, ⟨ω, rfl⟩, rfl⟩)
      have hρc : (Set.range ρ).Countable :=
        ((hcnt b).image (fun x => max x (a : WithTop ℝ≥0))).mono (by
          rintro _ ⟨ω, rfl⟩; exact ⟨τb ω, ⟨ω, rfl⟩, rfl⟩)
      have hρb : ∀ ω, ρ ω ≤ b := fun ω => max_le (min_le_right _ _) (by exact_mod_cast hab)
      have haρ : ∀ ω, (a : WithTop ℝ≥0) ≤ ρ ω := fun ω => le_max_right _ _
      have hib' := integrable_stoppedValue_cr hY hτb (fun ω => min_le_right _ _) (hcnt b)
      have hia' := integrable_stoppedValue_cr hY hτa (fun ω => min_le_right _ _) (hcnt a)
      have hiρ := integrable_stoppedValue_cr hY hρ hρb hρc
      have hpt : ∀ ω, stoppedValue Y τb ω - stoppedValue Y τa ω = stoppedValue Y ρ ω - Y a ω := by
        intro ω
        simp only [stoppedValue, τb, τa, ρ]
        rcases le_or_gt (dyUp m σ ω) (a : WithTop ℝ≥0) with h | h
        · have hb' : dyUp m σ ω ≤ (b : WithTop ℝ≥0) := h.trans (by exact_mod_cast hab)
          rw [min_eq_left hb', min_eq_left h, max_eq_right h, sub_self]
          exact (sub_eq_zero.mpr rfl).symm
        · have h1 : (a : WithTop ℝ≥0) ≤ min (dyUp m σ ω) (b : WithTop ℝ≥0) :=
            le_min h.le (by exact_mod_cast hab)
          rw [min_eq_right h.le, max_eq_left h1]; rfl
      have h1 : ∫ ω in A, (stoppedValue Y τb ω - stoppedValue Y τa ω) ∂P = 0 := by
        simp_rw [hpt]
        rw [integral_sub hiρ.integrableOn (hY.integrable a).integrableOn,
          setIntegral_stoppedValue_eq hY hρ haρ hρb hρc hA, sub_self]
      rw [integral_sub hib'.integrableOn hia'.integrableOn] at h1
      linarith
    exact tendsto_nhds_unique (hlimb A) ((hlima A).congr (fun m => (heq m).symm))
  exact (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le a) hib (fun s _ _ => hia.integrableOn)
    (fun s hs _ => (key s hs).symm) (hadapt a).aestronglyMeasurable).symm

end EthierKurtz.ItoAux

end

section

open MeasureTheory Filter Finset ProbabilityTheory
open scoped NNReal ENNReal Topology

namespace EthierKurtz.ItoAux

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

lemma stoppedProcess_coe_eq {Y : ℝ≥0 → Ω → ℝ} {τ : Ω → WithTop ℝ≥0} {ω : Ω} {x : ℝ≥0}
    (h : τ ω = x) (t : ℝ≥0) : stoppedProcess Y τ t ω = Y (min t x) ω := by
  simp only [stoppedProcess, h]
  rw [← WithTop.coe_min]; rfl

lemma stoppedProcess_top_eq {Y : ℝ≥0 → Ω → ℝ} {τ : Ω → WithTop ℝ≥0} {ω : Ω}
    (h : τ ω = ⊤) (t : ℝ≥0) : stoppedProcess Y τ t ω = Y t ω := by
  simp only [stoppedProcess, h, min_top_right]; rfl

lemma continuous_stoppedProcess {Y : ℝ≥0 → Ω → ℝ} (hYc : ∀ ω, Continuous (fun t => Y t ω))
    (τ : Ω → WithTop ℝ≥0) (ω : Ω) : Continuous (fun t => stoppedProcess Y τ t ω) := by
  cases h : τ ω with
  | top => simp_rw [stoppedProcess_top_eq h]; exact hYc ω
  | coe x =>
    simp_rw [stoppedProcess_coe_eq h]
    exact (hYc ω).comp (continuous_id.min continuous_const)

lemma stoppedProcess_of_lt {Y : ℝ≥0 → Ω → ℝ} {τ : Ω → WithTop ℝ≥0} {ω : Ω} {t : ℝ≥0}
    (h : (t : WithTop ℝ≥0) ≤ τ ω) : stoppedProcess Y τ t ω = Y t ω := by
  simp only [stoppedProcess, min_eq_left h]; rfl

end EthierKurtz.ItoAux

end

section

open MeasureTheory Filter Finset ProbabilityTheory
open scoped NNReal ENNReal Topology

namespace EthierKurtz.ItoAux

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

lemma stronglyMeasurable_of_ae_eq {P : Measure Ω} [P.IsComplete] {ℱ : Filtration ℝ≥0 m0}
    (hcomplete : ∀ s : Set Ω, MeasurableSet s → P s = 0 → MeasurableSet[ℱ 0] s) {t : ℝ≥0}
    {f g : Ω → ℝ} (hg : StronglyMeasurable[ℱ t] g) (hfg : f =ᵐ[P] g) :
    StronglyMeasurable[ℱ t] f := by
  have hnull : ∀ s : Set Ω, P s = 0 → MeasurableSet[ℱ t] s := fun s hs =>
    ℱ.mono (show (0:ℝ≥0) ≤ t from bot_le) _ (hcomplete s (NullMeasurableSet.of_null hs).measurable_of_complete hs)
  set D := {ω | f ω ≠ g ω} with hD
  have hDnull : P D = 0 := hfg
  refine Measurable.stronglyMeasurable ?_
  intro B hB
  have : f ⁻¹' B = (g ⁻¹' B \ D) ∪ (f ⁻¹' B ∩ D) := by
    ext ω
    by_cases h : ω ∈ D
    · simp [h]
    · have : f ω = g ω := by simpa [hD] using h
      simp [h, this]
  rw [this]
  exact ((hg.measurable hB).diff (hnull D hDnull)).union
    (hnull _ (measure_mono_null Set.inter_subset_right hDnull))

lemma localMart_shift {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℝ≥0 m0}
    {M : ℝ≥0 → Ω → ℝ} (hMa : Adapted ℱ M) (hMl : IsSourceLocalMartingale P ℱ M) :
    ∃ τ : ℕ → Ω → WithTop ℝ≥0, IsLocalizingSequence ℱ τ P ∧
      ∀ n, Martingale (stoppedProcess (fun t ω => M t ω - M 0 ω) (τ n)) ℱ P := by
  obtain ⟨τ, hτ, hmart⟩ := hMl
  refine ⟨τ, hτ, fun n => ?_⟩
  have hM0 : StronglyMeasurable[ℱ ⊥] (M 0) := (hMa 0).stronglyMeasurable
  have hM0i : Integrable (M 0) P := by
    have := (hmart 0).integrable 0
    refine this.congr (ae_of_all _ fun ω => ?_)
    simp only [stoppedProcess]
    rw [min_eq_left (by simp : ((0 : ℝ≥0) : WithTop ℝ≥0) ≤ τ 0 ω)]; rfl
  have hc := martingale_const_fun ℱ P hM0 hM0i
  have : stoppedProcess (fun t ω => M t ω - M 0 ω) (τ n) =
      stoppedProcess M (τ n) - fun _ => M 0 := by
    funext t ω; simp [stoppedProcess]
  rw [this]
  exact (hmart n).sub hc

lemma denseRange_rat_nnreal : DenseRange (fun q : ℚ => Real.toNNReal q) := by
  have hs : Function.Surjective Real.toNNReal := fun x => ⟨x, Real.toNNReal_coe⟩
  exact hs.denseRange.comp Rat.denseRange_cast continuous_real_toNNReal

lemma le_of_le_hitTime' {Z : ℝ≥0 → Ω → ℝ} (hZ : ∀ ω, Continuous (fun t => Z t ω)) {c : ℝ}
    {ω : Ω} {t : ℝ≥0} (ht : (t : WithTop ℝ≥0) ≤ hitTime Z c ω) (ht0 : t ≠ 0) :
    Z t ω ≤ c := by
  rcases (ht.lt_or_eq) with h | h
  · exact (lt_of_lt_hitTime hZ h).le
  · have hlim : Tendsto (fun s : ℝ≥0 => Z s ω) (𝓝[<] t) (𝓝 (Z t ω)) :=
      ((hZ ω).tendsto t).mono_left nhdsWithin_le_nhds
    have hne : (𝓝[<] t).NeBot := by
      rw [← pos_iff_ne_zero] at ht0
      exact nhdsLT_neBot_of_exists_lt ⟨0, ht0⟩
    refine le_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (lt_of_lt_hitTime hZ (by rw [← h]; exact_mod_cast hs)).le

lemma hitTime_mono {Z : ℝ≥0 → Ω → ℝ} (hZ : ∀ ω, Continuous (fun t => Z t ω)) {c c' : ℝ}
    (hcc : c ≤ c') (ω : Ω) : hitTime Z c ω ≤ hitTime Z c' ω := by
  classical
  cases h : hitTime Z c' ω with
  | top => exact le_top
  | coe x =>
    have := (hitTime_le_iff hZ c' ω x).mp (le_of_eq h)
    obtain ⟨u, hu, hcu⟩ := this
    exact (hitTime_le_iff hZ c ω x).mpr ⟨u, hu, hcc.trans hcu⟩

lemma eventually_lt_hitTime {Z : ℝ≥0 → Ω → ℝ} (hZ : ∀ ω, Continuous (fun t => Z t ω))
    (ω : Ω) (s : ℝ≥0) : ∀ᶠ k : ℕ in atTop, (s : WithTop ℝ≥0) < hitTime Z k ω := by
  obtain ⟨u, hu, humax⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := s)).exists_isMaxOn
    (Set.nonempty_Icc.mpr bot_le) (hZ ω).continuousOn
  obtain ⟨k0, hk0⟩ := exists_nat_gt (Z u ω)
  refine eventually_atTop.mpr ⟨k0, fun k hk => ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨v, hv, hkv⟩ := (hitTime_le_iff hZ k ω s).mp hcon
  have h1 := humax ⟨bot_le, hv⟩
  simp only [Set.mem_ofPred_eq] at h1
  have : (k0 : ℝ) ≤ k := by exact_mod_cast hk
  linarith

theorem exists_cont_integral {P : Measure Ω} [IsProbabilityMeasure P] [P.IsComplete]
    {ℱ : Filtration ℝ≥0 m0}
    (hcomplete : ∀ s : Set Ω, MeasurableSet s → P s = 0 → MeasurableSet[ℱ 0] s)
    {M H : ℝ≥0 → Ω → ℝ} (hMc : ∀ ω, Continuous (fun t => M t ω)) (hMa : Adapted ℱ M)
    (hMl : IsSourceLocalMartingale P ℱ M) (hHc : ∀ ω, Continuous (fun t => H t ω))
    (hHa : Adapted ℱ H) :
    ∃ J : ℝ≥0 → Ω → ℝ, (∀ ω, Continuous (fun t => J t ω)) ∧ Adapted ℱ J ∧
      ∀ s, TendstoInMeasure P (fun n => uSum H M s n) atTop (J s) := by
  classical
  obtain ⟨τ, hτ, hmart⟩ := localMart_shift hMa hMl
  set M' : ℝ≥0 → Ω → ℝ := fun t ω => M t ω - M 0 ω with hM'
  have hM'c : ∀ ω, Continuous (fun t => M' t ω) := fun ω => (hMc ω).sub continuous_const
  have hM'a : StronglyAdapted ℱ M' := fun t =>
    (hMa t).stronglyMeasurable.sub ((hMa 0).stronglyMeasurable.mono (ℱ.mono bot_le))
  have hHa' : StronglyAdapted ℱ H := fun t => (hHa t).stronglyMeasurable
  have hsum : ∀ s n ω, uSum H M s n ω = uSum H M' s n ω := by
    intro s n ω; unfold uSum
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [hM']; ring
  set Z : ℝ≥0 → Ω → ℝ := fun t ω => ‖M' t ω‖ ⊔ ‖H t ω‖ with hZ
  have hZc : ∀ ω, Continuous (fun t => Z t ω) := fun ω =>
    ((hM'c ω).norm).sup ((hHc ω).norm)
  have hZa : StronglyAdapted ℱ Z := fun t =>
    ((continuous_norm.comp continuous_fst).sup (continuous_norm.comp continuous_snd)
      ).comp_stronglyMeasurable ((hM'a t).prodMk (hHa' t))
  set σ : ℕ → Ω → WithTop ℝ≥0 := fun k => hitTime Z k with hσ
  have hσst : ∀ k, IsStoppingTime ℱ (σ k) := fun k => isStoppingTime_hitTime hZa hZc k
  set ρ : ℕ → Ω → WithTop ℝ≥0 := fun k ω => min (σ k ω) (τ k ω) with hρ
  have hρst : ∀ k, IsStoppingTime ℱ (ρ k) := fun k => (hσst k).min (hτ.isStoppingTime k)
  set N : ℕ → ℝ≥0 → Ω → ℝ := fun k => stoppedProcess M' (ρ k) with hN
  have hNmart : ∀ k, Martingale (N k) ℱ P := by
    intro k
    have h1 := martingale_stoppedProcess_of_continuous (hmart k)
      (continuous_stoppedProcess hM'c (τ k)) (hσst k)
    rw [stoppedProcess_stoppedProcess] at h1
    exact h1
  have hNc : ∀ k ω, Continuous (fun t => N k t ω) := fun k ω =>
    continuous_stoppedProcess hM'c _ ω
  have hZM : ∀ t ω, |M' t ω| ≤ Z t ω := fun t ω => by
    simp only [hZ, ← Real.norm_eq_abs]; exact le_sup_left
  have hZH : ∀ t ω, |H t ω| ≤ Z t ω := fun t ω => by
    simp only [hZ, ← Real.norm_eq_abs]; exact le_sup_right
  have hρσ : ∀ k ω, ρ k ω ≤ σ k ω := fun k ω => min_le_left _ _
  have hNb : ∀ (k : ℕ) t ω, |N k t ω| ≤ (k : ℝ) := by
    intro k t ω
    cases h : ρ k ω with
    | top =>
      have hσt : σ k ω = ⊤ := top_le_iff.mp (h ▸ hρσ k ω)
      simp only [hN]
      rw [stoppedProcess_top_eq h]
      have : (t : WithTop ℝ≥0) < hitTime Z k ω := by
        rw [show hitTime Z k ω = σ k ω from rfl, hσt]; exact WithTop.coe_lt_top t
      exact (hZM t ω).trans (lt_of_lt_hitTime hZc this).le
    | coe x =>
      simp only [hN]
      rw [stoppedProcess_coe_eq h]
      rcases eq_or_ne (min t x) 0 with h0 | h0
      · rw [h0]; simp [hM']
      · have hle : ((min t x : ℝ≥0) : WithTop ℝ≥0) ≤ hitTime Z k ω := by
          have : ((min t x : ℝ≥0) : WithTop ℝ≥0) ≤ ρ k ω := by
            rw [h]; exact_mod_cast min_le_right t x
          exact this.trans (hρσ k ω)
        exact (hZM _ ω).trans (le_of_le_hitTime' hZc hle h0)
  set Hk : ℕ → ℝ≥0 → Ω → ℝ := fun k t ω => max (-(k : ℝ)) (min (k : ℝ) (H t ω)) with hHk
  have hHkc : ∀ k ω, Continuous (fun t => Hk k t ω) := fun k ω =>
    continuous_const.max (continuous_const.min (hHc ω))
  have hHka : ∀ k, StronglyAdapted ℱ (Hk k) := fun k t =>
    (measurable_const.max (measurable_const.min (hHa t))).stronglyMeasurable
  have hHkb : ∀ (k : ℕ) t ω, |Hk k t ω| ≤ (k : ℝ) := by
    intro k t ω
    simp only [hHk]
    rw [abs_le]; constructor
    · exact le_max_left _ _
    · exact max_le (by have : (0:ℝ) ≤ k := Nat.cast_nonneg k; linarith) (min_le_left _ _)
  have hagree : ∀ k (s : ℝ≥0) n ω, (s : WithTop ℝ≥0) < ρ k ω →
      uSum H M s n ω = uSum (Hk k) (N k) s n ω := by
    intro k s n ω hs
    rw [hsum]
    have hpt : ∀ t : ℝ≥0, t ≤ s → M' t ω = N k t ω ∧ H t ω = Hk k t ω := by
      intro t ht
      have hts : (t : WithTop ℝ≥0) < ρ k ω := lt_of_le_of_lt (by exact_mod_cast ht) hs
      refine ⟨(stoppedProcess_of_lt hts.le).symm, ?_⟩
      have hZt : Z t ω < k := lt_of_lt_hitTime hZc (hts.trans_le (hρσ k ω))
      have hH : |H t ω| < k := (hZH t ω).trans_lt hZt
      rw [abs_lt] at hH
      simp only [hHk]
      rw [min_eq_right hH.2.le, max_eq_right hH.1.le]
    unfold uSum
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    have h1 : (j : ℝ≥0) * s / n ≤ s := grid_le s n j hj'.le
    have h2 : ((j : ℝ≥0) + 1) * s / n ≤ s := by exact_mod_cast grid_le s n (j + 1) hj'
    rw [(hpt _ h1).1, (hpt _ h1).2, (hpt _ h2).1]

  set T : ℕ → ℝ≥0 := fun k => (k : ℝ≥0) + 1 with hT
  have hbdd : ∀ k : ℕ, ∃ J : ℝ≥0 → Ω → ℝ, (∀ ω, Continuous (fun t => J t ω)) ∧
      StronglyAdapted ℱ J ∧ ∀ η > 0, ∃ n0, ∀ n ≥ n0, ∀ s ≤ T k,
        ∫⁻ ω, ENNReal.ofReal ((uSum (Hk k) (N k) s n ω - J s ω) ^ 2) ∂P ≤ ENNReal.ofReal η :=
    fun k => exists_cont_integral_bdd hcomplete (hNmart k) (hNb k) (hNc k) (hHka k) (hHkb k)
      (hHkc k) (T k) (by positivity)
  choose Jk hJkc hJka hJkL2 using hbdd
  have hJkm : ∀ k s, Measurable (Jk k s) := fun k s => ((hJka k s).mono (ℱ.le s)).measurable
  have hHkm : ∀ k t, StronglyMeasurable (Hk k t) := fun k t => (hHka k t).mono (ℱ.le t)
  have hNm : ∀ k t, StronglyMeasurable (N k t) := fun k t =>
    ((hNmart k).stronglyAdapted t).mono (ℱ.le t)
  have hρmeas : ∀ k (s : ℝ≥0), MeasurableSet {ω | (s : WithTop ℝ≥0) < ρ k ω} := by
    intro k s
    have e : {ω | (s : WithTop ℝ≥0) < ρ k ω} = {ω | ρ k ω ≤ s}ᶜ := by
      ext ω; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
    rw [e]; exact (ℱ.le s _ ((hρst k) s)).compl

  have hcons : ∀ k k' (s : ℝ≥0), s ≤ T k → s ≤ T k' → ∀ᵐ ω ∂P,
      ((s : WithTop ℝ≥0) < ρ k ω ∧ (s : WithTop ℝ≥0) < ρ k' ω) → Jk k s ω = Jk k' s ω := by
    intro k k' s hsk hsk'
    set E : Set Ω := {ω | (s : WithTop ℝ≥0) < ρ k ω ∧ (s : WithTop ℝ≥0) < ρ k' ω} with hE
    have hEm : MeasurableSet E := (hρmeas k s).inter (hρmeas k' s)
    set F : Ω → ℝ≥0∞ := E.indicator (fun ω => ENNReal.ofReal ((Jk k s ω - Jk k' s ω) ^ 2))
      with hF
    have hFm : Measurable F :=
      (((hJkm k s).sub (hJkm k' s)).pow_const 2).ennreal_ofReal.indicator hEm
    have hF0 : ∫⁻ ω, F ω ∂P = 0 := by
      refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) (zero_le)
      obtain ⟨n1, hn1⟩ := hJkL2 k ((ε : ℝ) / 4) (by positivity)
      obtain ⟨n2, hn2⟩ := hJkL2 k' ((ε : ℝ) / 4) (by positivity)
      have h1 := hn1 (max n1 n2) (le_max_left _ _) s hsk
      have h2 := hn2 (max n1 n2) (le_max_right _ _) s hsk'
      set n := max n1 n2
      calc ∫⁻ ω, F ω ∂P ≤ ∫⁻ ω, (2 * ENNReal.ofReal ((uSum (Hk k) (N k) s n ω - Jk k s ω) ^ 2) +
            2 * ENNReal.ofReal ((uSum (Hk k') (N k') s n ω - Jk k' s ω) ^ 2)) ∂P := by
            refine lintegral_mono fun ω => ?_
            by_cases hω : ω ∈ E
            · simp only [hF, Set.indicator_of_mem hω]
              have e1 := hagree k s n ω hω.1
              have e2 := hagree k' s n ω hω.2
              rw [← e1, ← e2]
              set c := uSum H M s n ω
              rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
                ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity)
                (by positivity)]
              refine ENNReal.ofReal_le_ofReal ?_
              nlinarith [sq_nonneg ((c - Jk k s ω) + (c - Jk k' s ω))]
            · simp only [hF, Set.indicator_of_notMem hω]; exact zero_le
        _ = 2 * ∫⁻ ω, ENNReal.ofReal ((uSum (Hk k) (N k) s n ω - Jk k s ω) ^ 2) ∂P +
            2 * ∫⁻ ω, ENNReal.ofReal ((uSum (Hk k') (N k') s n ω - Jk k' s ω) ^ 2) ∂P := by
            rw [lintegral_add_left, lintegral_const_mul, lintegral_const_mul]
            · exact ((((uSum_stronglyMeasurable (hHkm k') (hNm k') s n).measurable).sub
                (hJkm k' s)).pow_const 2).ennreal_ofReal
            · exact ((((uSum_stronglyMeasurable (hHkm k) (hNm k) s n).measurable).sub
                (hJkm k s)).pow_const 2).ennreal_ofReal
            · exact (((((uSum_stronglyMeasurable (hHkm k) (hNm k) s n).measurable).sub
                (hJkm k s)).pow_const 2).ennreal_ofReal).const_mul _
        _ ≤ 2 * ENNReal.ofReal ((ε : ℝ) / 4) + 2 * ENNReal.ofReal ((ε : ℝ) / 4) := by gcongr
        _ ≤ 0 + (ε : ℝ≥0∞) := by
            rw [zero_add, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_ofNat 2,
              ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
            apply ENNReal.ofReal_le_ofReal; linarith
    have hFae := (lintegral_eq_zero_iff' hFm.aemeasurable).mp hF0
    filter_upwards [hFae] with ω hω hEω
    have : ENNReal.ofReal ((Jk k s ω - Jk k' s ω) ^ 2) = 0 := by
      have := hω; simp only [hF, Pi.zero_apply, Set.indicator_of_mem (show ω ∈ E from hEω)] at this
      exact this
    rw [ENNReal.ofReal_eq_zero] at this
    nlinarith [sq_nonneg (Jk k s ω - Jk k' s ω)]

  set G : Set Ω := {ω | (∀ k k' (q : ℚ), Real.toNNReal q ≤ T k → Real.toNNReal q ≤ T k' →
      ((Real.toNNReal q : WithTop ℝ≥0) < ρ k ω ∧ (Real.toNNReal q : WithTop ℝ≥0) < ρ k' ω) →
        Jk k (Real.toNNReal q) ω = Jk k' (Real.toNNReal q) ω) ∧
      Tendsto (fun k => τ k ω) atTop (𝓝 ⊤)} with hG
  have hGae : ∀ᵐ ω ∂P, ω ∈ G := by
    have h1 : ∀ᵐ ω ∂P, ∀ k k' (q : ℚ), Real.toNNReal q ≤ T k → Real.toNNReal q ≤ T k' →
        ((Real.toNNReal q : WithTop ℝ≥0) < ρ k ω ∧ (Real.toNNReal q : WithTop ℝ≥0) < ρ k' ω) →
          Jk k (Real.toNNReal q) ω = Jk k' (Real.toNNReal q) ω := by
      rw [ae_all_iff]; intro k; rw [ae_all_iff]; intro k'; rw [ae_all_iff]; intro q
      by_cases h1 : Real.toNNReal q ≤ T k
      · by_cases h2 : Real.toNNReal q ≤ T k'
        · filter_upwards [hcons k k' _ h1 h2] with ω hω _ _ hE using hω hE
        · exact ae_of_all _ fun ω _ h => absurd h h2
      · exact ae_of_all _ fun ω h => absurd h h1
    filter_upwards [h1, hτ.tendsto_top] with ω hω1 hω2 using ⟨hω1, hω2⟩
  have hev : ∀ ω ∈ G, ∀ s : ℝ≥0, ∀ᶠ k in atTop, s < T k ∧ (s : WithTop ℝ≥0) < ρ k ω := by
    intro ω hω s
    have h1 : ∀ᶠ k : ℕ in atTop, s < T k := by
      obtain ⟨k0, hk0⟩ := exists_nat_gt s
      refine eventually_atTop.mpr ⟨k0, fun k hk => ?_⟩
      simp only [hT]
      calc s < k0 := hk0
        _ ≤ k := by exact_mod_cast hk
        _ < (k : ℝ≥0) + 1 := lt_add_one _
    have h2 : ∀ᶠ k in atTop, (s : WithTop ℝ≥0) < τ k ω :=
      hω.2.eventually (lt_mem_nhds (WithTop.coe_lt_top s))
    have h3 := eventually_lt_hitTime hZc ω s
    filter_upwards [h1, h2, h3] with k hk1 hk2 hk3 using ⟨hk1, lt_min hk3 hk2⟩
  have hagreeR : ∀ ω ∈ G, ∀ k k' (s : ℝ≥0), s < T k → s < T k' →
      (s : WithTop ℝ≥0) < ρ k ω → (s : WithTop ℝ≥0) < ρ k' ω → Jk k s ω = Jk k' s ω := by
    intro ω hω k k' s h1 h2 h3 h4
    set U : Set ℝ≥0 := {u | u < T k ∧ u < T k' ∧ (u : WithTop ℝ≥0) < ρ k ω ∧
      (u : WithTop ℝ≥0) < ρ k' ω} with hU
    have hUo : IsOpen U :=
      (isOpen_lt continuous_id continuous_const).inter ((isOpen_lt continuous_id continuous_const).inter
        ((isOpen_lt WithTop.continuous_coe continuous_const).inter
          (isOpen_lt WithTop.continuous_coe continuous_const)))
    have heq : Set.EqOn (fun u => Jk k u ω) (fun u => Jk k' u ω)
        (U ∩ Set.range (fun q : ℚ => Real.toNNReal q)) := by
      rintro u ⟨hu, q, rfl⟩
      exact hω.1 k k' q hu.1.le hu.2.1.le ⟨hu.2.2.1, hu.2.2.2⟩
    exact heq.closure (hJkc k ω) (hJkc k' ω)
      (denseRange_rat_nnreal.open_subset_closure_inter hUo ⟨h1, h2, h3, h4⟩)

  set J : ℝ≥0 → Ω → ℝ := fun s ω => if ω ∈ G then limUnder atTop (fun k => Jk k s ω) else 0
    with hJ
  have hJeq : ∀ ω ∈ G, ∀ s k, s < T k → (s : WithTop ℝ≥0) < ρ k ω → J s ω = Jk k s ω := by
    intro ω hω s k h1 h2
    have hlim : Tendsto (fun j => Jk j s ω) atTop (𝓝 (Jk k s ω)) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [hev ω hω s] with j hj
      exact hagreeR ω hω k j s h1 hj.1 h2 hj.2
    simp only [hJ, if_pos hω]; exact hlim.limUnder_eq
  have hJc : ∀ ω, Continuous (fun t => J t ω) := by
    intro ω
    by_cases hω : ω ∈ G
    · rw [continuous_iff_continuousAt]; intro s0
      obtain ⟨k, hk1, hk2⟩ := (hev ω hω (s0 + 1)).exists
      have : (fun t => J t ω) =ᶠ[𝓝 s0] (fun t => Jk k t ω) := by
        filter_upwards [Iio_mem_nhds (lt_add_one s0)] with t ht
        exact hJeq ω hω t k (lt_trans ht hk1) (lt_of_le_of_lt (by exact_mod_cast ht.le) hk2)
      exact ((hJkc k ω).continuousAt).congr this.symm
    · simp only [hJ, if_neg hω]; exact continuous_const
  have hJa : Adapted ℱ J := by
    intro s
    have hlimm : StronglyMeasurable[ℱ s] (fun ω => limUnder atTop (fun k => Jk k s ω)) :=
      @StronglyMeasurable.limUnder ℕ Ω ℝ (ℱ s) _ _ atTop _ (fun k => Jk k s) _ _
        (fun k => hJka k s)
    have hae : J s =ᵐ[P] (fun ω => limUnder atTop (fun k => Jk k s ω)) := by
      filter_upwards [hGae] with ω hω; simp [hJ, hω]
    exact (stronglyMeasurable_of_ae_eq hcomplete hlimm hae).measurable
  refine ⟨J, hJc, hJa, fun s => ?_⟩
  set B : ℕ → Set Ω := fun k => {ω | ¬ ((s : WithTop ℝ≥0) < ρ k ω)} with hB
  have hBm : ∀ k, MeasurableSet (B k) := fun k => (hρmeas k s).compl
  have hBlim : Tendsto (fun k => P (B k)) atTop (𝓝 0) := by
    set C : ℕ → Set Ω := fun k => ⋃ j ≥ k, B j with hC
    have hCanti : Antitone C := fun a b hab =>
      Set.biUnion_subset_biUnion_left (fun j hj => le_trans hab hj)
    have hCm : ∀ k, NullMeasurableSet (C k) P := fun k =>
      (MeasurableSet.biUnion (Set.to_countable _) fun j _ => hBm j).nullMeasurableSet
    have h1 := tendsto_measure_iInter_atTop hCm hCanti ⟨0, measure_ne_top _ _⟩
    have h2 : P (⋂ k, C k) = 0 := by
      refine measure_mono_null ?_ (ae_iff.mp hGae)
      intro ω hω hωG
      obtain ⟨k0, hk0⟩ := eventually_atTop.mp (hev ω hωG s)
      have := Set.mem_iInter.mp hω k0
      obtain ⟨j, hj, hjB⟩ := Set.mem_iUnion₂.mp this
      exact hjB (hk0 j hj).2
    rw [h2] at h1
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun k => zero_le)
      (fun k => measure_mono (Set.subset_biUnion_of_mem (u := B) (le_refl k)))
  have hTev : ∀ᶠ k : ℕ in atTop, s < T k := by
    obtain ⟨k0, hk0⟩ := exists_nat_gt s
    refine eventually_atTop.mpr ⟨k0, fun k hk => ?_⟩
    simp only [hT]
    calc s < k0 := hk0
      _ ≤ k := by exact_mod_cast hk
      _ < (k : ℝ≥0) + 1 := lt_add_one _
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  by_cases hδtop : δ = ⊤
  · exact Eventually.of_forall fun n => hδtop ▸ le_top
  have hδ2 : 0 < δ / 2 := ENNReal.half_pos hδ.ne'
  obtain ⟨k, hkB, hkT⟩ := ((hBlim.eventually (gt_mem_nhds hδ2)).and hTev).exists
  have hδ2r : 0 < (δ / 2).toReal :=
    ENNReal.toReal_pos hδ2.ne' (ENNReal.div_ne_top hδtop two_ne_zero)
  set η : ℝ := ε ^ 2 * (δ / 2).toReal with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨n0, hn0⟩ := hJkL2 k η hη0
  refine eventually_atTop.mpr ⟨n0, fun n hn => ?_⟩
  have hL2 := hn0 n hn s hkT.le
  set X : Ω → ℝ := fun ω => uSum (Hk k) (N k) s n ω - Jk k s ω with hX
  have hXm : Measurable X :=
    ((uSum_stronglyMeasurable (hHkm k) (hNm k) s n).measurable).sub (hJkm k s)
  have hsub : {ω | ε ≤ dist (uSum H M s n ω) (J s ω)} ⊆
      ({ω | ω ∉ G} ∪ B k) ∪ {ω | ENNReal.ofReal (ε ^ 2) ≤ ENNReal.ofReal (X ω ^ 2)} := by
    intro ω hω
    by_cases hG' : ω ∈ G
    · by_cases hB' : ω ∈ B k
      · exact Or.inl (Or.inr hB')
      · right
        have hlt : (s : WithTop ℝ≥0) < ρ k ω := not_not.mp hB'
        have e1 := hagree k s n ω hlt
        have e2 := hJeq ω hG' s k hkT hlt
        simp only [Set.mem_ofPred_eq, Real.dist_eq, e1, e2] at hω ⊢
        apply ENNReal.ofReal_le_ofReal
        have : ε ≤ |X ω| := hω
        nlinarith [abs_nonneg (X ω), sq_abs (X ω)]
    · exact Or.inl (Or.inl hG')
  have hP3 : P {ω | ENNReal.ofReal (ε ^ 2) ≤ ENNReal.ofReal (X ω ^ 2)} ≤ δ / 2 := by
    have h := mul_meas_ge_le_lintegral₀ (μ := P) ((hXm.pow_const 2).ennreal_ofReal.aemeasurable)
      (ENNReal.ofReal (ε ^ 2))
    have h' := ennreal_le_of_mul_le (by positivity : 0 < ε ^ 2) (h.trans hL2)
    refine h'.trans (le_of_eq ?_)
    rw [hη, mul_div_cancel_left₀ _ (by positivity), ENNReal.ofReal_toReal
      (ENNReal.div_ne_top hδtop two_ne_zero)]
  calc P {ω | ε ≤ dist (uSum H M s n ω) (J s ω)}
      ≤ P (({ω | ω ∉ G} ∪ B k) ∪ {ω | ENNReal.ofReal (ε ^ 2) ≤ ENNReal.ofReal (X ω ^ 2)}) :=
        measure_mono hsub
    _ ≤ P {ω | ω ∉ G} + P (B k) + P {ω | ENNReal.ofReal (ε ^ 2) ≤ ENNReal.ofReal (X ω ^ 2)} :=
        (measure_union_le _ _).trans (add_le_add_left (measure_union_le _ _) _)
    _ ≤ 0 + δ / 2 + δ / 2 := by
        gcongr
        exact le_of_eq (ae_iff.mp hGae)
    _ = δ := by rw [zero_add, ENNReal.add_halves]

end EthierKurtz.ItoAux

end

section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

namespace PeskirShiryaev.LocalTime.LT

variable {Ω : Type*} [MeasurableSpace Ω]
set_option linter.unusedSectionVars false

namespace E3Aux

variable {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›}

lemma meas_section {H : ℝ≥0 → Ω → ℝ} (hH : IsProgressive ℱ H) (ω : Ω) :
    Measurable (fun s : ℝ => H s.toNNReal ω) := by
  have hg : ∀ n : ℕ, Measurable (fun s : ℝ≥0 => H (min s (n : ℝ≥0)) ω) := by
    intro n
    have h1 : Measurable[_, Subtype.instMeasurableSpace.prod (ℱ (n : ℝ≥0))]
        (fun s : ℝ≥0 => ((⟨min s (n : ℝ≥0), Set.mem_Iic.mpr (min_le_right _ _)⟩ : Set.Iic (n : ℝ≥0)), ω)) :=
      (Measurable.subtype_mk (measurable_id.min measurable_const)).prodMk measurable_const
    exact (hH (n : ℝ≥0)).comp h1
  have hlim : Tendsto (fun n : ℕ => fun s : ℝ≥0 => H (min s (n : ℝ≥0)) ω) atTop
      (𝓝 (fun s => H s ω)) := by
    rw [tendsto_pi_nhds]
    intro s
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop ⌈s⌉₊] with n hn
    have : s ≤ (n : ℝ≥0) := (Nat.le_ceil s).trans (by exact_mod_cast hn)
    simp [min_eq_left this]
  exact (measurable_of_tendsto_metrizable hg hlim).comp measurable_real_toNNReal

lemma adapted_of_ae {P : Measure Ω} [P.IsComplete]
    (hcomplete : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    {f g : ℝ≥0 → Ω → ℝ} (hg : Adapted ℱ g) (h : ∀ t, ∀ᵐ ω ∂P, f t ω = g t ω) :
    Adapted ℱ f := fun t =>
  (EthierKurtz.ItoAux.stronglyMeasurable_of_ae_eq hcomplete (hg t).stronglyMeasurable
    (h t)).measurable

lemma adapted_of_ae' {P : Measure Ω} [P.IsComplete]
    (hcomplete : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    {f g : ℝ≥0 → Ω → ℝ} (hg : Adapted ℱ g) (h : ∀ᵐ ω ∂P, ∀ t, f t ω = g t ω) :
    Adapted ℱ f :=
  adapted_of_ae hcomplete hg (fun t => h.mono fun _ hω => hω t)

lemma clockIntegral_one (K : IncreasingClock Ω) (t : ℝ≥0) (ω : Ω) :
    clockIntegral K (fun _ _ => (1 : ℝ)) t ω = K.value t ω := by
  unfold clockIntegral IncreasingClock.value
  rw [integral_const, smul_eq_mul, mul_one, measureReal_def, Measure.restrict_apply_univ,
    StieltjesFunction.measure_Ioc, K.zero_nonpos ω 0 le_rfl, sub_zero]
  exact ENNReal.toReal_ofReal (by
    have := (K.path ω).mono (show (0 : ℝ) ≤ t from t.2)
    rwa [K.zero_nonpos ω 0 le_rfl] at this)

lemma clm_adapted {P : Measure Ω} {M : ℝ≥0 → Ω → ℝ}
    (h : ContinuousLocalMartingale P ℱ M) : Adapted ℱ M := h.1

lemma intClock_ae {P : Measure Ω} {K : IncreasingClock Ω} {h : ℝ≥0 → Ω → ℝ}
    (hnn : ∀ t ω, 0 ≤ h t ω) (hint : ClockIntegrable P K h) :
    ∀ᵐ ω ∂P, ∀ t, (intClock K h).value t ω = clockIntegral K h t ω := by
  filter_upwards [hint] with ω hω t using intClock_value hnn hω t

lemma adapted_intClock {P : Measure Ω} [P.IsComplete]
    (hcomplete : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    {K : IncreasingClock Ω} {h : ℝ≥0 → Ω → ℝ} (hK : Adapted ℱ K.value)
    (hh : IsProgressive ℱ h) (hnn : ∀ t ω, 0 ≤ h t ω) (hint : ClockIntegrable P K h) :
    Adapted ℱ (intClock K h).value :=
  adapted_of_ae' hcomplete (adapted_clockIntegral hK hh) (intClock_ae hnn hint)

lemma isProgressive_pos {H : ℝ≥0 → Ω → ℝ} (hH : IsProgressive ℱ H) :
    IsProgressive ℱ (fun t ω => max (H t ω) 0) := fun i => (hH i).max measurable_const

lemma isProgressive_neg {H : ℝ≥0 → Ω → ℝ} (hH : IsProgressive ℱ H) :
    IsProgressive ℱ (fun t ω => max (-H t ω) 0) := fun i => (hH i).neg.max measurable_const

lemma isProgressive_mul {H G : ℝ≥0 → Ω → ℝ} (hH : IsProgressive ℱ H) (hG : IsProgressive ℱ G) :
    IsProgressive ℱ (fun t ω => H t ω * G t ω) := fun i => (hH i).mul (hG i)

lemma isProgressive_sq {H : ℝ≥0 → Ω → ℝ} (hH : IsProgressive ℱ H) :
    IsProgressive ℱ (fun t ω => H t ω ^ 2) := fun i => (hH i).pow_const 2

lemma isProgressive_lin {H G : ℝ≥0 → Ω → ℝ} (hH : IsProgressive ℱ H) (hG : IsProgressive ℱ G)
    (a b : ℝ) : IsProgressive ℱ (fun t ω => a * H t ω + b * G t ω) := fun i =>
  ((hH i).const_mul a).add ((hG i).const_mul b)

lemma ci_of_le {P : Measure Ω} {K : IncreasingClock Ω} {f g : ℝ≥0 → Ω → ℝ}
    (hf : ClockIntegrable P K f) (hg : IsProgressive ℱ g)
    (hle : ∀ t ω, |g t ω| ≤ f t ω) : ClockIntegrable P K g := by
  filter_upwards [hf] with ω hω t
  refine Integrable.mono' (hω t) (meas_section hg ω).aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall (fun s => by simpa [Real.norm_eq_abs] using hle _ ω)

lemma ci_of_bound {P : Measure Ω} {K : IncreasingClock Ω} {H B : ℝ≥0 → Ω → ℝ}
    (hH : IsProgressive ℱ H) (hB : ∀ ω, Continuous (fun t => B t ω))
    (hHB : ∀ t ω, |H t ω| ≤ B t ω) : ClockIntegrable P K H :=
  Filter.Eventually.of_forall fun ω t =>
    integrableOn_of_bound (meas_section hH ω) (hB ω) (fun t => hHB t ω) t

lemma ci_add {P : Measure Ω} {K : IncreasingClock Ω} {f g : ℝ≥0 → Ω → ℝ}
    (hf : ClockIntegrable P K f) (hg : ClockIntegrable P K g) :
    ClockIntegrable P K (fun t ω => f t ω + g t ω) := by
  filter_upwards [hf, hg] with ω h1 h2 t using (h1 t).add (h2 t)

lemma max_sub_max_neg (x : ℝ) : max x 0 - max (-x) 0 = x := by
  rcases le_total x 0 with h | h
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring

lemma abs_pos_part_le (x : ℝ) : |max x 0| ≤ |x| := by
  rw [abs_of_nonneg (le_max_right _ _)]; exact max_le (le_abs_self x) (abs_nonneg x)

lemma abs_neg_part_le (x : ℝ) : |max (-x) 0| ≤ |x| := by
  rw [abs_of_nonneg (le_max_right _ _)]; exact max_le (neg_le_abs x) (abs_nonneg x)

lemma clockIntegral_of_zero {Q : IncreasingClock Ω} {ω : Ω} (hQ : ∀ t, Q.value t ω = 0)
    (f : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) : clockIntegral Q f t ω = 0 := by
  unfold clockIntegral
  have : (Q.path ω).measure.restrict (Set.Ioc 0 (t : ℝ)) = 0 := by
    rw [Measure.restrict_eq_zero, StieltjesFunction.measure_Ioc]
    have h1 := hQ t
    have h0 := Q.zero_nonpos ω 0 le_rfl
    simp only [IncreasingClock.value] at h1
    rw [h1, h0]; simp
  rw [this, integral_zero_measure]

lemma iob {K : IncreasingClock Ω} {f B : ℝ≥0 → Ω → ℝ} (hf : IsProgressive ℱ f)
    (hB : ∀ ω, Continuous (fun t => B t ω)) (hfB : ∀ t ω, |f t ω| ≤ B t ω) (ω : Ω) (t : ℝ≥0) :
    IntegrableOn (fun s : ℝ => f s.toNNReal ω) (Set.Ioc 0 (t : ℝ)) (K.path ω).measure :=
  integrableOn_of_bound (meas_section hf ω) (hB ω) (fun t => hfB t ω) t

lemma valsplit (C : IncreasingClock Ω) {G : ℝ≥0 → Ω → ℝ} (hG : IsProgressive ℱ G)
    (hGb : ∀ t ω, |G t ω| ≤ 1) (t : ℝ≥0) (ω : Ω) :
    (intClock C (fun t ω => max (G t ω) 0)).value t ω -
      (intClock C (fun t ω => max (-G t ω) 0)).value t ω = clockIntegral C G t ω := by
  have hp := isProgressive_pos hG
  have hm := isProgressive_neg hG
  have b1 : ∀ t ω, |max (G t ω) 0| ≤ 1 := fun t ω => (abs_pos_part_le _).trans (hGb t ω)
  have b2 : ∀ t ω, |max (-G t ω) 0| ≤ 1 := fun t ω => (abs_neg_part_le _).trans (hGb t ω)
  have i1 := fun t => iob (K := C) (B := fun _ _ => 1) hp (fun _ => continuous_const) b1 ω t
  have i2 := fun t => iob (K := C) (B := fun _ _ => 1) hm (fun _ => continuous_const) b2 ω t
  rw [intClock_value (fun _ _ => le_max_right _ _) i1, intClock_value (fun _ _ => le_max_right _ _) i2]
  unfold clockIntegral
  rw [← integral_sub (i1 t) (i2 t)]
  congr 1; funext s; exact max_sub_max_neg _

lemma split_int (C : IncreasingClock Ω) {G H B : ℝ≥0 → Ω → ℝ} (hG : IsProgressive ℱ G)
    (hH : IsProgressive ℱ H) (hGb : ∀ t ω, |G t ω| ≤ 1)
    (hB : ∀ ω, Continuous (fun t => B t ω)) (hHB : ∀ t ω, |H t ω| ≤ B t ω) (t : ℝ≥0) (ω : Ω) :
    clockIntegral (intClock C (fun t ω => max (G t ω) 0)) H t ω -
      clockIntegral (intClock C (fun t ω => max (-G t ω) 0)) H t ω =
      clockIntegral C (fun s w => H s w * G s w) t ω := by
  have hp := isProgressive_pos hG
  have hm := isProgressive_neg hG
  have b1 : ∀ t ω, |max (G t ω) 0| ≤ 1 := fun t ω => (abs_pos_part_le _).trans (hGb t ω)
  have b2 : ∀ t ω, |max (-G t ω) 0| ≤ 1 := fun t ω => (abs_neg_part_le _).trans (hGb t ω)
  rw [clockIntegral_intClock (fun _ _ => le_max_right _ _)
      (iob (K := C) (B := fun _ _ => 1) hp (fun _ => continuous_const) b1 ω)
      (meas_section hp ω) (meas_section hH ω),
    clockIntegral_intClock (fun _ _ => le_max_right _ _)
      (iob (K := C) (B := fun _ _ => 1) hm (fun _ => continuous_const) b2 ω)
      (meas_section hm ω) (meas_section hH ω)]
  have i1 : IntegrableOn (fun s : ℝ => max (G s.toNNReal ω) 0 * H s.toNNReal ω)
      (Set.Ioc 0 (t : ℝ)) (C.path ω).measure :=
    iob (K := C) (f := fun t ω => max (G t ω) 0 * H t ω) (isProgressive_mul hp hH) hB
      (fun t ω => by
        rw [abs_mul]; nlinarith [b1 t ω, hHB t ω, abs_nonneg (max (G t ω) 0), abs_nonneg (H t ω)])
      ω t
  have i2 : IntegrableOn (fun s : ℝ => max (-G s.toNNReal ω) 0 * H s.toNNReal ω)
      (Set.Ioc 0 (t : ℝ)) (C.path ω).measure :=
    iob (K := C) (f := fun t ω => max (-G t ω) 0 * H t ω) (isProgressive_mul hm hH) hB
      (fun t ω => by
        rw [abs_mul]; nlinarith [b2 t ω, hHB t ω, abs_nonneg (max (-G t ω) 0), abs_nonneg (H t ω)])
      ω t
  unfold clockIntegral
  rw [← integral_sub i1 i2]
  congr 1; funext s; rw [← sub_mul, max_sub_max_neg, mul_comm]

lemma ci_lin_eq {C : IncreasingClock Ω} {H₁ H₂ : ℝ≥0 → Ω → ℝ} {ω : Ω} {t : ℝ≥0}
    (i1 : IntegrableOn (fun s : ℝ => H₁ s.toNNReal ω) (Set.Ioc 0 (t : ℝ)) (C.path ω).measure)
    (i2 : IntegrableOn (fun s : ℝ => H₂ s.toNNReal ω) (Set.Ioc 0 (t : ℝ)) (C.path ω).measure)
    (a b : ℝ) :
    clockIntegral C (fun t ω => a * H₁ t ω + b * H₂ t ω) t ω =
      a * clockIntegral C H₁ t ω + b * clockIntegral C H₂ t ω := by
  unfold clockIntegral
  rw [integral_add (i1.const_mul a) (i2.const_mul b), integral_const_mul, integral_const_mul]

lemma ci_sq_eq {C : IncreasingClock Ω} {H₁ H₂ : ℝ≥0 → Ω → ℝ} {ω : Ω} {t : ℝ≥0}
    (i1 : IntegrableOn (fun s : ℝ => H₁ s.toNNReal ω ^ 2) (Set.Ioc 0 (t : ℝ)) (C.path ω).measure)
    (i12 : IntegrableOn (fun s : ℝ => H₁ s.toNNReal ω * H₂ s.toNNReal ω) (Set.Ioc 0 (t : ℝ))
      (C.path ω).measure)
    (i2 : IntegrableOn (fun s : ℝ => H₂ s.toNNReal ω ^ 2) (Set.Ioc 0 (t : ℝ)) (C.path ω).measure)
    (a b : ℝ) :
    clockIntegral C (fun s w => (a * H₁ s w + b * H₂ s w) ^ 2) t ω =
      a ^ 2 * clockIntegral C (fun s w => H₁ s w ^ 2) t ω +
        2 * a * b * clockIntegral C (fun s w => H₁ s w * H₂ s w) t ω +
        b ^ 2 * clockIntegral C (fun s w => H₂ s w ^ 2) t ω := by
  unfold clockIntegral
  have e : (fun s : ℝ => (a * H₁ s.toNNReal ω + b * H₂ s.toNNReal ω) ^ 2) = fun s =>
      a ^ 2 * H₁ s.toNNReal ω ^ 2 + 2 * a * b * (H₁ s.toNNReal ω * H₂ s.toNNReal ω) +
        b ^ 2 * H₂ s.toNNReal ω ^ 2 := by
    funext s; ring
  rw [e, integral_add ?_ (i2.const_mul _),
    integral_add (i1.const_mul _) (i12.const_mul _), integral_const_mul, integral_const_mul,
    integral_const_mul]
  exact (i1.const_mul _).add (i12.const_mul _)
lemma two_pow_pos' (n : ℕ) : (0 : ℝ≥0) < 2 ^ n := pow_pos (by norm_num) n

lemma dyLeft_le (n : ℕ) (x : ℝ≥0) : dyLeft n x ≤ x := by
  unfold dyLeft
  rw [div_le_iff₀ (two_pow_pos' n)]
  rcases Nat.eq_zero_or_pos (⌈(2 : ℝ≥0) ^ n * x⌉₊) with h | h
  · rw [h]; simp
  · have h1 := Nat.ceil_lt_add_one (show (0:ℝ≥0) ≤ (2 : ℝ≥0) ^ n * x by positivity)
    have : ((⌈(2 : ℝ≥0) ^ n * x⌉₊ - 1 : ℕ) : ℝ≥0) + 1 = (⌈(2 : ℝ≥0) ^ n * x⌉₊ : ℝ≥0) := by
      rw [← Nat.cast_add_one, Nat.sub_add_cancel h]
    rw [mul_comm x]
    have h2 : ((⌈(2 : ℝ≥0) ^ n * x⌉₊ - 1 : ℕ) : ℝ≥0) + 1 < (2 : ℝ≥0) ^ n * x + 1 := by
      rw [this]; exact h1
    exact (lt_of_add_lt_add_right h2).le

lemma le_dyLeft (n : ℕ) (x : ℝ≥0) : (x : ℝ) - (1 / 2) ^ n ≤ dyLeft n x := by
  unfold dyLeft
  have hp : (0 : ℝ) < 2 ^ n := pow_pos (by norm_num) n
  rcases Nat.eq_zero_or_pos (⌈(2 : ℝ≥0) ^ n * x⌉₊) with h | h
  · rw [Nat.ceil_eq_zero] at h
    have hx : x = 0 := by
      have := le_antisymm h (by positivity)
      rcases mul_eq_zero.1 this with h' | h'
      · exact absurd h' (two_pow_pos' n).ne'
      · exact h'
    subst hx; simp
  · have h1 := Nat.le_ceil ((2 : ℝ≥0) ^ n * x)
    have hc : (((⌈(2 : ℝ≥0) ^ n * x⌉₊ - 1 : ℕ) : ℝ≥0) : ℝ) =
        (⌈(2 : ℝ≥0) ^ n * x⌉₊ : ℝ) - 1 := by
      rw [NNReal.coe_natCast, Nat.cast_sub h]; simp
    have h1' : (2 : ℝ) ^ n * x ≤ (⌈(2 : ℝ≥0) ^ n * x⌉₊ : ℝ) := by exact_mod_cast h1
    rw [NNReal.coe_div, hc, NNReal.coe_pow, NNReal.coe_ofNat, le_div_iff₀ hp, sub_mul,
      one_div_pow, div_mul_cancel₀ _ hp.ne']
    linarith

lemma tendsto_dyLeft (x : ℝ≥0) : Tendsto (fun n => dyLeft n x) atTop (𝓝 x) := by
  rw [← NNReal.tendsto_coe]
  have hl : Tendsto (fun n : ℕ => (x : ℝ) - (1 / 2) ^ n) atTop (𝓝 x) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).const_sub (x : ℝ)
    simpa using this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds (le_dyLeft · x)
    (fun n => by exact_mod_cast dyLeft_le n x)

lemma meas_iSup' {X : Type*} (m : MeasurableSpace X) {f : ℕ × ℕ → X → ℝ}
    (hf : ∀ i, Measurable[m] (f i)) : Measurable[m] (fun ω => ⨆ i, f i ω) := by
  let _inst := m; exact Measurable.iSup hf

noncomputable def env (H : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  sSup ((fun u : ℝ≥0 => |H (u * t) ω|) '' Set.Icc 0 1)

lemma env_cont {H : ℝ≥0 → Ω → ℝ} (hHc : ∀ ω, Continuous (fun t => H t ω)) (ω : Ω) :
    Continuous (fun t => env H t ω) :=
  isCompact_Icc.continuous_sSup (f := fun t u => |H (u * t) ω|)
    (continuous_abs.comp ((hHc ω).comp (continuous_snd.mul continuous_fst)))

lemma env_bdd {H : ℝ≥0 → Ω → ℝ} (hHc : ∀ ω, Continuous (fun t => H t ω)) (t : ℝ≥0) (ω : Ω) :
    BddAbove ((fun u : ℝ≥0 => |H (u * t) ω|) '' Set.Icc 0 1) :=
  (isCompact_Icc.image (continuous_abs.comp
    ((hHc ω).comp (continuous_id.mul continuous_const)))).bddAbove

lemma le_env {H : ℝ≥0 → Ω → ℝ} (hHc : ∀ ω, Continuous (fun t => H t ω)) {s t : ℝ≥0}
    (hst : s ≤ t) (ω : Ω) : |H s ω| ≤ env H t ω := by
  rcases (bot_le : (0 : ℝ≥0) ≤ t).eq_or_lt with h | h
  · subst h
    have hs : s = 0 := le_antisymm hst bot_le
    subst hs
    exact le_csSup (env_bdd hHc 0 ω) ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩
  · refine le_csSup (env_bdd hHc t ω) ⟨s / t, ⟨bot_le, div_le_one_of_le₀ hst bot_le⟩, ?_⟩
    show |H (s / t * t) ω| = |H s ω|
    rw [div_mul_cancel₀ s h.ne']

lemma env_eq_iSup {H : ℝ≥0 → Ω → ℝ} (hHc : ∀ ω, Continuous (fun t => H t ω)) (t : ℝ≥0)
    (ω : Ω) : env H t ω = ⨆ q : ℕ × ℕ, |H (min ((q.1 : ℝ≥0) / 2 ^ q.2) 1 * t) ω| := by
  have hb := env_bdd hHc t ω
  have hmem : ∀ q : ℕ × ℕ, min ((q.1 : ℝ≥0) / 2 ^ q.2) 1 ∈ Set.Icc (0 : ℝ≥0) 1 :=
    fun q => ⟨bot_le, min_le_right _ _⟩
  have hle : ∀ q : ℕ × ℕ, |H (min ((q.1 : ℝ≥0) / 2 ^ q.2) 1 * t) ω| ≤ env H t ω :=
    fun q => le_csSup hb ⟨_, hmem q, rfl⟩
  have hb' : BddAbove (Set.range fun q : ℕ × ℕ =>
      |H (min ((q.1 : ℝ≥0) / 2 ^ q.2) 1 * t) ω|) := ⟨env H t ω, by
    rintro _ ⟨q, rfl⟩; exact hle q⟩
  refine le_antisymm (csSup_le ((Set.nonempty_Icc.mpr zero_le_one).image _) ?_) (ciSup_le hle)
  rintro _ ⟨u, hu, rfl⟩
  have hc : Continuous fun v : ℝ≥0 => |H (v * t) ω| :=
    continuous_abs.comp ((hHc ω).comp (continuous_id.mul continuous_const))
  have ht := (hc.tendsto u).comp (tendsto_dyLeft u)
  refine le_of_tendsto' ht (fun n => ?_)
  have e : dyLeft n u = min (((⌈(2 : ℝ≥0) ^ n * u⌉₊ - 1 : ℕ) : ℝ≥0) / 2 ^ n) 1 :=
    (min_eq_left ((dyLeft_le n u).trans hu.2)).symm
  show |H (dyLeft n u * t) ω| ≤ _
  rw [e]; exact le_ciSup hb' (⌈(2 : ℝ≥0) ^ n * u⌉₊ - 1, n)

lemma env_adapted {H : ℝ≥0 → Ω → ℝ} (hHc : ∀ ω, Continuous (fun t => H t ω))
    (hHa : Adapted ℱ H) : Adapted ℱ (env H) := by
  intro t
  have e : env H t = fun ω => ⨆ q : ℕ × ℕ, |H (min ((q.1 : ℝ≥0) / 2 ^ q.2) 1 * t) ω| :=
    funext (env_eq_iSup hHc t)
  rw [e]
  refine meas_iSup' (ℱ t) (fun q => continuous_abs.measurable.comp ((hHa _).mono (ℱ.mono ?_) le_rfl))
  exact mul_le_of_le_one_left bot_le (min_le_right _ _)

section Cov

variable {P : Measure Ω} [IsProbabilityMeasure P] [P.IsComplete]

lemma cov_of_density
    (hcomplete : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    {M : ℝ≥0 → Ω → ℝ} {Q R : IncreasingClock Ω} {H J N g : ℝ≥0 → Ω → ℝ}
    (hJ : IsStochInt P ℱ M R H J) (hQa : Adapted ℱ Q.value) (hN : ContinuousLocalMartingale P ℱ N)
    (hg : IsProgressive ℱ g) (hgi : ClockIntegrable P Q g)
    (hgH : ClockIntegrable P Q (fun s w => g s w * H s w))
    (hMN : ContinuousLocalMartingale P ℱ
      (fun t ω => M t ω * N t ω - clockIntegral Q g t ω)) :
    ContinuousLocalMartingale P ℱ
      (fun t ω => J t ω * N t ω - clockIntegral Q (fun s w => g s w * H s w) t ω) := by
  obtain ⟨⟨hb, hprog, _hint, _hint2, hJc, _hJM, _hJ2⟩, hcov⟩ := hJ
  have hMa : Adapted ℱ M := hb.1.1
  have hgp : IsProgressive ℱ (fun t ω => max (g t ω) 0) := isProgressive_pos hg
  have hgm : IsProgressive ℱ (fun t ω => max (-g t ω) 0) := isProgressive_neg hg
  have hnp : ∀ t ω, 0 ≤ max (g t ω) 0 := fun _ _ => le_max_right _ _
  have hnm : ∀ t ω, 0 ≤ max (-g t ω) 0 := fun _ _ => le_max_right _ _
  have hgpi : ClockIntegrable P Q (fun t ω => max (g t ω) 0) := by
    filter_upwards [hgi] with ω hω t using (hω t).pos_part
  have hgmi : ClockIntegrable P Q (fun t ω => max (-g t ω) 0) := by
    filter_upwards [hgi] with ω hω t using (hω t).neg_part
  have hC₁ := adapted_intClock hcomplete hQa hgp hnp hgpi
  have hC₂ := adapted_intClock hcomplete hQa hgm hnm hgmi
  have hval : ∀ᵐ ω ∂P, ∀ t, clockIntegral Q g t ω =
      (intClock Q (fun t ω => max (g t ω) 0)).value t ω -
        (intClock Q (fun t ω => max (-g t ω) 0)).value t ω := by
    filter_upwards [intClock_ae hnp hgpi, intClock_ae hnm hgmi, hgi] with ω h1 h2 h3 t
    rw [h1, h2]; unfold clockIntegral
    rw [← integral_sub (h3 t).pos_part (h3 t).neg_part]
    congr 1; funext s; exact (max_sub_max_neg _).symm
  have hMN' : ContinuousLocalMartingale P ℱ (fun t ω => M t ω * N t ω -
      ((intClock Q (fun t ω => max (g t ω) 0)).value t ω -
        (intClock Q (fun t ω => max (-g t ω) 0)).value t ω)) := by
    refine clm_congr hcomplete hMN (fun t => ((hMa t).mul (hN.1 t)).sub ((hC₁ t).sub (hC₂ t))) ?_
    filter_upwards [hval] with ω h t; rw [h t]
  have hi : ∀ (gg : ℝ≥0 → Ω → ℝ), IsProgressive ℱ gg → (∀ t ω, 0 ≤ gg t ω) →
      ClockIntegrable P Q gg → (∀ t ω, |gg t ω| ≤ |g t ω|) →
      ClockIntegrable P (intClock Q gg) H := by
    intro gg hgg hn hgi' hle
    filter_upwards [hgi', hgH] with ω h1 h2 t
    rw [integrableOn_intClock_iff hn h1 (meas_section hgg ω) (meas_section hprog ω) t]
    refine Integrable.mono' (h2 t).norm ((meas_section hgg ω).mul
      (meas_section hprog ω)).aestronglyMeasurable ?_
    exact Eventually.of_forall fun s => by
      simp only [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hle _ _) (abs_nonneg _)
  have hi₁ := hi _ hgp hnp hgpi (fun t ω => abs_pos_part_le _)
  have hi₂ := hi _ hgm hnm hgmi (fun t ω => abs_neg_part_le _)
  have key := hcov N _ _ hN hC₁ hC₂ hMN' hi₁ hi₂
  refine clm_congr hcomplete key (fun t => ((hJc.1 t).mul (hN.1 t)).sub
    (adapted_clockIntegral hQa (isProgressive_mul hg hprog) t)) ?_
  filter_upwards [hgpi, hgmi, hgH] with ω h1 h2 h3 t
  rw [clockIntegral_intClock hnp h1 (meas_section hgp ω) (meas_section hprog ω),
    clockIntegral_intClock hnm h2 (meas_section hgm ω) (meas_section hprog ω)]
  have i1 : IntegrableOn (fun s : ℝ => max (g s.toNNReal ω) 0 * H s.toNNReal ω)
      (Set.Ioc 0 (t : ℝ)) (Q.path ω).measure :=
    Integrable.mono' (h3 t).norm ((meas_section hgp ω).mul (meas_section hprog ω)).aestronglyMeasurable
      (Eventually.of_forall fun s => by
        simp only [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (abs_pos_part_le _) (abs_nonneg _))
  have i2 : IntegrableOn (fun s : ℝ => max (-g s.toNNReal ω) 0 * H s.toNNReal ω)
      (Set.Ioc 0 (t : ℝ)) (Q.path ω).measure :=
    Integrable.mono' (h3 t).norm ((meas_section hgm ω).mul (meas_section hprog ω)).aestronglyMeasurable
      (Eventually.of_forall fun s => by
        simp only [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (abs_neg_part_le _) (abs_nonneg _))
  unfold clockIntegral
  rw [← integral_sub i1 i2]
  congr 2; funext s; rw [← sub_mul, max_sub_max_neg]

lemma covar
    (hcomplete : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    {M : ℝ≥0 → Ω → ℝ} {Q : IncreasingClock Ω} {H₁ H₂ J₁ J₂ : ℝ≥0 → Ω → ℝ}
    (h₁ : IsStochInt P ℱ M Q H₁ J₁) (h₂ : HasMartingaleIntegral P ℱ M Q H₂ J₂) :
    ContinuousLocalMartingale P ℱ
      (fun t ω => J₁ t ω * J₂ t ω - clockIntegral Q (fun s w => H₁ s w * H₂ s w) t ω) := by
  obtain ⟨_, hp₂, hi₂, hi₂', hJ₂c, hJ₂M, _⟩ := h₂
  have hp₁ := h₁.1.2.1
  have hsq₁ := h₁.1.2.2.2.1
  have hgH : ClockIntegrable P Q (fun s w => H₂ s w * H₁ s w) := by
    refine ci_of_le (ci_add hsq₁ hi₂') (isProgressive_mul hp₂ hp₁) (fun t ω => ?_)
    rw [abs_mul]; nlinarith [abs_nonneg (H₁ t ω), abs_nonneg (H₂ t ω), sq_abs (H₁ t ω),
      sq_abs (H₂ t ω), sq_nonneg (|H₁ t ω| - |H₂ t ω|)]
  have hMN : ContinuousLocalMartingale P ℱ
      (fun t ω => M t ω * J₂ t ω - clockIntegral Q H₂ t ω) := by
    have : (fun t ω => M t ω * J₂ t ω - clockIntegral Q H₂ t ω) =
        (fun t ω => J₂ t ω * M t ω - clockIntegral Q H₂ t ω) := by
      funext t ω; ring
    rw [this]; exact hJ₂M
  have := cov_of_density hcomplete h₁ h₁.1.1.2.1 hJ₂c hp₂ hi₂ hgH hMN
  have e : (fun s w => H₂ s w * H₁ s w) = (fun s w => H₁ s w * H₂ s w) := by
    funext s w; ring
  rw [e] at this; exact this

end Cov

end E3Aux

section Engine

variable {P : Measure Ω} [IsProbabilityMeasure P] [P.IsComplete]
  {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›}

open E3Aux

theorem exists_isStochInt_cont_pf
    (hcomplete : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    {M : ℝ≥0 → Ω → ℝ} {Q : IncreasingClock Ω} (hMQ : HasBracket P ℱ M Q)
    {H : ℝ≥0 → Ω → ℝ} (hHc : ∀ ω, Continuous (fun t => H t ω)) (hHa : Adapted ℱ H) :
    ∃ J : ℝ≥0 → Ω → ℝ, (∀ ω, Continuous (fun t => J t ω)) ∧ IsStochInt P ℱ M Q H J ∧
      ∀ t, TendstoInMeasure P (fun n => rsum n H M t) atTop (J t) := by
  obtain ⟨J', hJc, hJ', hconv⟩ := isStochInt_limit hcomplete hMQ
    (H := fun n t ω => H (dyLeft n t) ω) (H' := H) (K := E3Aux.env H)
    (E3Aux.env_cont hHc) (E3Aux.env_adapted hHc hHa)
    (fun n t ω => E3Aux.le_env hHc (E3Aux.dyLeft_le n t) ω)
    (fun t ω => ((hHc ω).tendsto t).comp (E3Aux.tendsto_dyLeft t))
    (fun n => isStochInt_rsum hcomplete hMQ hHc hHa n)
  exact ⟨J', hJc, hJ', hconv⟩

theorem isStochInt_unique_pf
    (hcomplete : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    {M : ℝ≥0 → Ω → ℝ} {Q : IncreasingClock Ω} {H J J' : ℝ≥0 → Ω → ℝ}
    (hJ : IsStochInt P ℱ M Q H J) (hJ' : HasMartingaleIntegral P ℱ M Q H J') :
    ∀ᵐ ω ∂P, ∀ t, J' t ω = J t ω := by
  have hc := covar hcomplete hJ hJ'
  have e : (fun s w => H s w * H s w) = (fun s w => H s w ^ 2) := by funext s w; ring
  rw [e] at hc
  have h2 := hJ.1.2.2.2.2.2.2
  have h2' := hJ'.2.2.2.2.2.2
  have D := clm_add hcomplete (clm_sub hcomplete h2' (clm_const_mul hc 2)) h2
  have eD : (fun t ω => ((J' t ω) ^ 2 - clockIntegral Q (fun s w => (H s w) ^ 2) t ω -
      2 * (J t ω * J' t ω - clockIntegral Q (fun s w => H s w ^ 2) t ω)) +
      ((J t ω) ^ 2 - clockIntegral Q (fun s w => (H s w) ^ 2) t ω)) =
      (fun t ω => (J' t ω - J t ω) ^ 2) := by
    funext t ω; ring
  rw [eD] at D
  filter_upwards [clm_nonneg_eq_zero D (Eventually.of_forall fun ω t => sq_nonneg _)]
    with ω hω t
  have := hω t
  rw [sq_eq_zero_iff, sub_eq_zero] at this
  exact this

theorem isStochInt_one_pf {M : ℝ≥0 → Ω → ℝ} {Q : IncreasingClock Ω} (hMQ : HasBracket P ℱ M Q) :
    IsStochInt P ℱ M Q (fun _ _ => 1) M := by
  have hp : IsProgressive ℱ (fun (_ : ℝ≥0) (_ : Ω) => (1 : ℝ)) := fun _ => measurable_const
  have hci : ∀ K : IncreasingClock Ω, ClockIntegrable P K (fun _ _ => (1 : ℝ)) := fun K =>
    ci_of_bound (B := fun _ _ => 1) hp (fun _ => continuous_const) (fun _ _ => by simp)
  have e1 : (fun t ω => M t ω * M t ω - clockIntegral Q (fun _ _ => (1 : ℝ)) t ω) =
      (fun t ω => (M t ω) ^ 2 - Q.value t ω) := by
    funext t ω; rw [clockIntegral_one]; ring
  have e2 : (fun t ω => (M t ω) ^ 2 - clockIntegral Q (fun s w => ((fun _ _ => (1 : ℝ)) s w) ^ 2) t ω) =
      (fun t ω => (M t ω) ^ 2 - Q.value t ω) := by
    funext t ω; simp only [one_pow]; rw [clockIntegral_one]
  refine ⟨⟨hMQ, hp, hci Q, ?_, hMQ.1, ?_, ?_⟩, ?_⟩
  · have : (fun t ω => ((fun (_ : ℝ≥0) (_ : Ω) => (1 : ℝ)) t ω) ^ 2) = fun _ _ => (1 : ℝ) := by
      funext t ω; simp
    rw [this]; exact hci Q
  · rw [e1]; exact hMQ.2.2
  · rw [e2]; exact hMQ.2.2
  · intro N C₁ C₂ _ _ _ hMN _ _
    have e : (fun t ω => M t ω * N t ω - (clockIntegral C₁ (fun _ _ => (1 : ℝ)) t ω -
        clockIntegral C₂ (fun _ _ => (1 : ℝ)) t ω)) =
        (fun t ω => M t ω * N t ω - (C₁.value t ω - C₂.value t ω)) := by
      funext t ω; rw [clockIntegral_one, clockIntegral_one]
    rw [e]; exact hMN

theorem hasBracket_of_isStochInt_pf
    (hcomplete : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    {M : ℝ≥0 → Ω → ℝ} {Q : IncreasingClock Ω} {G J : ℝ≥0 → Ω → ℝ}
    (hJ : IsStochInt P ℱ M Q G J) :
    HasBracket P ℱ J (intClock Q (fun s ω => G s ω ^ 2)) := by
  obtain ⟨⟨hb, hprog, _hint, hint2, hJc, _hJM, hJ2⟩, _⟩ := hJ
  have hC := adapted_intClock hcomplete hb.2.1 (isProgressive_sq hprog)
    (fun _ _ => sq_nonneg _) hint2
  refine ⟨hJc, hC, clm_congr hcomplete hJ2 (fun t => ((hJc.1 t).pow_const 2).sub (hC t)) ?_⟩
  filter_upwards [intClock_ae (fun _ _ => sq_nonneg _) hint2] with ω h t
  rw [h t]

theorem isStochInt_assoc_pf
    (hcomplete : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    {M : ℝ≥0 → Ω → ℝ} {Q : IncreasingClock Ω} {G N' H J K : ℝ≥0 → Ω → ℝ}
    (hG : IsStochInt P ℱ M Q G N') (hGb : ∀ t ω, |G t ω| ≤ 1)
    (hH : IsStochInt P ℱ N' (intClock Q (fun s ω => G s ω ^ 2)) H J)
    (hHK : LocBddBy ℱ H K) :
    IsStochInt P ℱ M Q (fun t ω => H t ω * G t ω) J := by
  obtain ⟨hK, _hKa, hHK'⟩ := hHK
  have hGp := hG.1.2.1
  have hHp := hH.1.2.1
  have hpos := isProgressive_pos hGp
  have hneg := isProgressive_neg hGp
  have b1 : ∀ t ω, |max (G t ω) 0| ≤ 1 := fun t ω => (abs_pos_part_le _).trans (hGb t ω)
  have b2 : ∀ t ω, |max (-G t ω) 0| ≤ 1 := fun t ω => (abs_neg_part_le _).trans (hGb t ω)
  have hHG : ∀ t ω, |H t ω * G t ω| ≤ K t ω := fun t ω => by
    rw [abs_mul]; nlinarith [hGb t ω, hHK' t ω, abs_nonneg (H t ω), abs_nonneg (G t ω)]
  have hGH : ∀ t ω, |G t ω * H t ω| ≤ K t ω := fun t ω => by rw [mul_comm]; exact hHG t ω
  have hG2 : ∀ t ω, |G t ω ^ 2| ≤ 1 := fun t ω => by
    rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hGb t ω)
  have ad : ∀ C : IncreasingClock Ω, Adapted ℱ C.value → ∀ g : ℝ≥0 → Ω → ℝ, IsProgressive ℱ g →
      (∀ t ω, 0 ≤ g t ω) → (∀ t ω, |g t ω| ≤ 1) → Adapted ℱ (intClock C g).value :=
    fun C hC g hg hn hb => adapted_intClock hcomplete hC hg hn
      (ci_of_bound (B := fun _ _ => 1) hg (fun _ => continuous_const) hb)
  refine ⟨⟨hG.1.1, isProgressive_mul hHp hGp, ci_of_bound (isProgressive_mul hHp hGp) hK hHG,
    ?_, hH.1.2.2.2.2.1, ?_, ?_⟩, ?_⟩
  · refine ci_of_bound (B := fun t ω => K t ω ^ 2) (isProgressive_sq (isProgressive_mul hHp hGp))
      (fun ω => (hK ω).pow 2) (fun t ω => ?_)
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hHG t ω) 2
  · have h := cov_of_density hcomplete hH hG.1.1.2.1 hG.1.1.1 hGp hG.1.2.2.1
      (ci_of_bound (isProgressive_mul hGp hHp) hK hGH) hG.1.2.2.2.2.2.1
    have e : (fun s w => G s w * H s w) = (fun s w => H s w * G s w) := by funext s w; ring
    rw [e] at h; exact h
  · have h := hH.1.2.2.2.2.2.2
    have e : (fun t ω => J t ω ^ 2 - clockIntegral (intClock Q fun s ω => G s ω ^ 2)
        (fun s w => H s w ^ 2) t ω) =
        (fun t ω => J t ω ^ 2 - clockIntegral Q (fun s w => (H s w * G s w) ^ 2) t ω) := by
      funext t ω
      rw [clockIntegral_intClock (fun _ _ => sq_nonneg _)
        (iob (K := Q) (B := fun _ _ => 1) (isProgressive_sq hGp) (fun _ => continuous_const) hG2 ω)
        (meas_section (isProgressive_sq hGp) ω) (meas_section (isProgressive_sq hHp) ω)]
      congr 2; funext s w; ring
    rw [e] at h; exact h
  · intro N C₁ C₂ hN hC₁ hC₂ hMN _ _
    have ciG : ∀ C : IncreasingClock Ω, ClockIntegrable P C G := fun C =>
      ci_of_bound (B := fun _ _ => 1) hGp (fun _ => continuous_const) hGb
    have ciH : ∀ C : IncreasingClock Ω, ClockIntegrable P C H := fun C => ci_of_bound hHp hK hHK'
    have h1 := hG.2 N C₁ C₂ hN hC₁ hC₂ hMN (ciG C₁) (ciG C₂)
    have hD₁ : Adapted ℱ (clockAdd (intClock C₁ fun t ω => max (G t ω) 0)
        (intClock C₂ fun t ω => max (-G t ω) 0)).value := by
      intro t
      have : (clockAdd (intClock C₁ fun t ω => max (G t ω) 0)
          (intClock C₂ fun t ω => max (-G t ω) 0)).value t = fun ω =>
          (intClock C₁ fun t ω => max (G t ω) 0).value t ω +
            (intClock C₂ fun t ω => max (-G t ω) 0).value t ω := by
        funext ω; simp [clockAdd]
      rw [this]
      exact (ad C₁ hC₁ _ hpos (fun _ _ => le_max_right _ _) b1 t).add
        (ad C₂ hC₂ _ hneg (fun _ _ => le_max_right _ _) b2 t)
    have hD₂ : Adapted ℱ (clockAdd (intClock C₁ fun t ω => max (-G t ω) 0)
        (intClock C₂ fun t ω => max (G t ω) 0)).value := by
      intro t
      have : (clockAdd (intClock C₁ fun t ω => max (-G t ω) 0)
          (intClock C₂ fun t ω => max (G t ω) 0)).value t = fun ω =>
          (intClock C₁ fun t ω => max (-G t ω) 0).value t ω +
            (intClock C₂ fun t ω => max (G t ω) 0).value t ω := by
        funext ω; simp [clockAdd]
      rw [this]
      exact (ad C₁ hC₁ _ hneg (fun _ _ => le_max_right _ _) b2 t).add
        (ad C₂ hC₂ _ hpos (fun _ _ => le_max_right _ _) b1 t)
    have h2 : ContinuousLocalMartingale P ℱ (fun t ω => N' t ω * N t ω -
        ((clockAdd (intClock C₁ fun t ω => max (G t ω) 0)
          (intClock C₂ fun t ω => max (-G t ω) 0)).value t ω -
         (clockAdd (intClock C₁ fun t ω => max (-G t ω) 0)
          (intClock C₂ fun t ω => max (G t ω) 0)).value t ω)) := by
      have e : (fun t ω => N' t ω * N t ω -
          ((clockAdd (intClock C₁ fun t ω => max (G t ω) 0)
            (intClock C₂ fun t ω => max (-G t ω) 0)).value t ω -
           (clockAdd (intClock C₁ fun t ω => max (-G t ω) 0)
            (intClock C₂ fun t ω => max (G t ω) 0)).value t ω)) =
          (fun t ω => N' t ω * N t ω - (clockIntegral C₁ G t ω - clockIntegral C₂ G t ω)) := by
        funext t ω
        simp only [clockAdd, clockOf_value]
        rw [← valsplit C₁ hGp hGb t ω, ← valsplit C₂ hGp hGb t ω]; ring
      rw [e]; exact h1
    have h3 := hH.2 N _ _ hN hD₁ hD₂ h2 (ciH _) (ciH _)
    have e : (fun t ω => J t ω * N t ω -
        (clockIntegral (clockAdd (intClock C₁ fun t ω => max (G t ω) 0)
          (intClock C₂ fun t ω => max (-G t ω) 0)) H t ω -
         clockIntegral (clockAdd (intClock C₁ fun t ω => max (-G t ω) 0)
          (intClock C₂ fun t ω => max (G t ω) 0)) H t ω)) =
        (fun t ω => J t ω * N t ω - (clockIntegral C₁ (fun s w => H s w * G s w) t ω -
          clockIntegral C₂ (fun s w => H s w * G s w) t ω)) := by
      funext t ω
      rw [clockIntegral_clockAdd (iob hHp hK hHK' ω t) (iob hHp hK hHK' ω t),
        clockIntegral_clockAdd (iob hHp hK hHK' ω t) (iob hHp hK hHK' ω t),
        ← split_int C₁ hGp hHp hGb hK hHK' t ω, ← split_int C₂ hGp hHp hGb hK hHK' t ω]
      ring
    rw [e] at h3; exact h3

theorem E3Aux.isStochInt_linear_of_ci
    (hcomplete : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    {M : ℝ≥0 → Ω → ℝ} {Q : IncreasingClock Ω} {H₁ H₂ J₁ J₂ : ℝ≥0 → Ω → ℝ}
    (h₁ : IsStochInt P ℱ M Q H₁ J₁) (h₂ : IsStochInt P ℱ M Q H₂ J₂) (a b : ℝ)
    (hci : ∀ C : IncreasingClock Ω, ClockIntegrable P C (fun t ω => a * H₁ t ω + b * H₂ t ω) →
      ClockIntegrable P C H₁ ∧ ClockIntegrable P C H₂) :
    IsStochInt P ℱ M Q (fun t ω => a * H₁ t ω + b * H₂ t ω)
      (fun t ω => a * J₁ t ω + b * J₂ t ω) := by
  obtain ⟨⟨hb, hp₁, hi₁, hs₁, hJ₁, hJ₁M, hJ₁2⟩, hcov₁⟩ := h₁
  obtain ⟨⟨_, hp₂, hi₂, hs₂, hJ₂, hJ₂M, hJ₂2⟩, hcov₂⟩ := h₂
  have hp := isProgressive_lin hp₁ hp₂ a b
  have hQa : Adapted ℱ Q.value := hb.2.1
  have hMa : Adapted ℱ M := hb.1.1
  have hJ := clm_add hcomplete (clm_const_mul hJ₁ a) (clm_const_mul hJ₂ b)
  have hi12 : ClockIntegrable P Q (fun s w => H₁ s w * H₂ s w) := by
    refine ci_of_le (ci_add hs₁ hs₂) (isProgressive_mul hp₁ hp₂) (fun t ω => ?_)
    rw [abs_mul]; nlinarith [abs_nonneg (H₁ t ω), abs_nonneg (H₂ t ω), sq_abs (H₁ t ω),
      sq_abs (H₂ t ω), sq_nonneg (|H₁ t ω| - |H₂ t ω|)]
  have h12 := covar hcomplete ⟨⟨hb, hp₁, hi₁, hs₁, hJ₁, hJ₁M, hJ₁2⟩, hcov₁⟩
    ⟨hb, hp₂, hi₂, hs₂, hJ₂, hJ₂M, hJ₂2⟩
  refine ⟨⟨hb, hp, ?_, ?_, hJ, ?_, ?_⟩, ?_⟩
  · filter_upwards [hi₁, hi₂] with ω h1 h2 t using ((h1 t).const_mul a).add ((h2 t).const_mul b)
  · have hs : ClockIntegrable P Q (fun t ω => (2 * a ^ 2) * H₁ t ω ^ 2 + (2 * b ^ 2) * H₂ t ω ^ 2) := by
      filter_upwards [hs₁, hs₂] with ω h1 h2 t using
        ((h1 t).const_mul (2 * a ^ 2)).add ((h2 t).const_mul (2 * b ^ 2))
    refine ci_of_le hs (isProgressive_sq hp) (fun t ω => ?_)
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg (a * H₁ t ω - b * H₂ t ω)]
  · refine clm_congr hcomplete (clm_add hcomplete (clm_const_mul hJ₁M a) (clm_const_mul hJ₂M b))
      (fun t => (((hJ.1 t)).mul (hMa t)).sub (adapted_clockIntegral hQa hp t)) ?_
    filter_upwards [hi₁, hi₂] with ω h1 h2 t
    rw [ci_lin_eq (h1 t) (h2 t)]; ring
  · refine clm_congr hcomplete (clm_add hcomplete (clm_add hcomplete (clm_const_mul hJ₁2 (a ^ 2))
      (clm_const_mul h12 (2 * a * b))) (clm_const_mul hJ₂2 (b ^ 2)))
      (fun t => (((hJ.1 t)).pow_const 2).sub (adapted_clockIntegral hQa (isProgressive_sq hp) t)) ?_
    filter_upwards [hs₁, hs₂, hi12] with ω h1 h2 h3 t
    rw [ci_sq_eq (h1 t) (h3 t) (h2 t)]; ring
  · intro N C₁ C₂ hN hC₁ hC₂ hMN hc₁ hc₂
    obtain ⟨hc₁1, hc₁2⟩ := hci C₁ hc₁
    obtain ⟨hc₂1, hc₂2⟩ := hci C₂ hc₂
    have X₁ := hcov₁ N C₁ C₂ hN hC₁ hC₂ hMN hc₁1 hc₂1
    have X₂ := hcov₂ N C₁ C₂ hN hC₁ hC₂ hMN hc₁2 hc₂2
    refine clm_congr hcomplete (clm_add hcomplete (clm_const_mul X₁ a) (clm_const_mul X₂ b))
      (fun t => ((hJ.1 t).mul (hN.1 t)).sub ((adapted_clockIntegral hC₁ hp t).sub
        (adapted_clockIntegral hC₂ hp t))) ?_
    filter_upwards [hc₁1, hc₁2, hc₂1, hc₂2] with ω h1 h2 h3 h4 t
    rw [ci_lin_eq (h1 t) (h2 t), ci_lin_eq (h3 t) (h4 t)]; ring

theorem isStochInt_linear_pf
    (hcomplete : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    {M : ℝ≥0 → Ω → ℝ} {Q : IncreasingClock Ω} {H₁ H₂ J₁ J₂ K₁ K₂ : ℝ≥0 → Ω → ℝ}
    (h₁ : IsStochInt P ℱ M Q H₁ J₁) (h₂ : IsStochInt P ℱ M Q H₂ J₂)
    (hK₁ : LocBddBy ℱ H₁ K₁) (hK₂ : LocBddBy ℱ H₂ K₂) (a b : ℝ) :
    IsStochInt P ℱ M Q (fun t ω => a * H₁ t ω + b * H₂ t ω)
      (fun t ω => a * J₁ t ω + b * J₂ t ω) :=
  E3Aux.isStochInt_linear_of_ci hcomplete h₁ h₂ a b fun _ _ =>
    ⟨ci_of_bound h₁.1.2.1 hK₁.1 hK₁.2.2, ci_of_bound h₂.1.2.1 hK₂.1 hK₂.2.2⟩

theorem isStochInt_zero_integrator_pf {M : ℝ≥0 → Ω → ℝ} {Q : IncreasingClock Ω}
    {H J : ℝ≥0 → Ω → ℝ} (hJ : IsStochInt P ℱ M Q H J)
    (hQ : ∀ᵐ ω ∂P, ∀ t, Q.value t ω = 0) : ∀ᵐ ω ∂P, ∀ t, J t ω = 0 := by
  have hU := hJ.1.2.2.2.2.2.2
  have hpos : ∀ᵐ ω ∂P, ∀ t,
      0 ≤ (J t ω) ^ 2 - clockIntegral Q (fun s w => (H s w) ^ 2) t ω := by
    filter_upwards [hQ] with ω hω t
    rw [clockIntegral_of_zero hω]; simpa using sq_nonneg (J t ω)
  filter_upwards [clm_nonneg_eq_zero hU hpos, hQ] with ω h1 h2 t
  have := h1 t
  rw [clockIntegral_of_zero h2, sub_zero] at this
  exact pow_eq_zero_iff (two_ne_zero) |>.mp this

end Engine

end PeskirShiryaev.LocalTime.LT

end

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
open PeskirShiryaev.LocalTime PeskirShiryaev.LocalTime.LT

theorem solution {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [P.IsComplete] {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›}
    (hcomplete : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    {M : ℝ≥0 → Ω → ℝ} {Q : IncreasingClock Ω} {H₁ H₂ J₁ J₂ K₁ K₂ : ℝ≥0 → Ω → ℝ}
    (h₁ : IsStochInt P ℱ M Q H₁ J₁) (h₂ : IsStochInt P ℱ M Q H₂ J₂)
    (hK₁ : LocBddBy ℱ H₁ K₁) (hK₂ : LocBddBy ℱ H₂ K₂) (a b : ℝ) :
    IsStochInt P ℱ M Q (fun t ω => a * H₁ t ω + b * H₂ t ω)
      (fun t ω => a * J₁ t ω + b * J₂ t ω) :=
  PeskirShiryaev.LocalTime.LT.isStochInt_linear_pf hcomplete h₁ h₂ hK₁ hK₂ a b
