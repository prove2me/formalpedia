-- Prove2me | solution 1 for FisherInfoIneq.fii_smoothed
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-06T19:39:24.895977+00:00
-- url     : https://prove2.me/submissions/dfa84b4a-2f5f-4fcd-a486-b3d147e5876d

import Mathlib
import Definitions.hex_ef.hex_19.Def_FisherInfoIneq_fisherInfo
import Theorems.hex_52.hex_1b.Thm_FisherInfoIneq_lemma_1
import Theorems.hex_89.hex_dd.Thm_FisherInfoIneq_condVar_data_processing
import Theorems.hex_78.hex_02.Thm_FisherInfoIneq_mmse_split

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
open FisherInfoIneq

namespace FisherInfoIneqM5

lemma isMarkovChain_of_comp {Ω α β γ : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace α]
    [mβ : MeasurableSpace β] [MeasurableSpace γ] (P : Measure Ω) [IsFiniteMeasure P]
    (W : Ω → α) (X : Ω → β) (f : β → γ) (hW : Measurable W) (hX : Measurable X)
    (hf : Measurable f) :
    IsMarkovChain P W X (f ∘ X) := by
  intro A B hA hB
  have hmX_le : MeasurableSpace.comap X mβ ≤ mΩ := hX.comap_le
  set gA : Ω → ℝ := (W ⁻¹' A).indicator (fun _ => (1 : ℝ))
  set gB : Ω → ℝ := ((f ∘ X) ⁻¹' B).indicator (fun _ => (1 : ℝ))
  have hsetA : MeasurableSet (W ⁻¹' A) := hW hA
  have hsetB_mX : MeasurableSet[MeasurableSpace.comap X mβ] ((f ∘ X) ⁻¹' B) :=
    ⟨f ⁻¹' B, hf hB, rfl⟩
  have hsetB : MeasurableSet ((f ∘ X) ⁻¹' B) := hmX_le _ hsetB_mX
  have hsmB_mX : StronglyMeasurable[MeasurableSpace.comap X mβ] gB :=
    stronglyMeasurable_const.indicator hsetB_mX
  have hintA : Integrable gA P := (integrable_const (1 : ℝ)).indicator hsetA
  have hintB : Integrable gB P := (integrable_const (1 : ℝ)).indicator hsetB
  have hintAB : Integrable (gA * gB) P := by
    have hrew : gA * gB = (W ⁻¹' A ∩ (f ∘ X) ⁻¹' B).indicator (fun _ => (1 : ℝ)) := by
      ext ω
      by_cases h1 : ω ∈ W ⁻¹' A <;> by_cases h2 : ω ∈ (f ∘ X) ⁻¹' B <;>
        simp [gA, gB, h1, h2]
    rw [hrew]
    exact (integrable_const (1 : ℝ)).indicator (hsetA.inter hsetB)
  have hmul : P[gA * gB | MeasurableSpace.comap X mβ] =ᵐ[P]
      P[gA | MeasurableSpace.comap X mβ] * gB :=
    condExp_mul_of_stronglyMeasurable_right hsmB_mX hintAB hintA
  have hcondB : P[gB | MeasurableSpace.comap X mβ] = gB :=
    condExp_of_stronglyMeasurable hmX_le hsmB_mX hintB
  filter_upwards [hmul] with ω hω
  change P[gA * gB | MeasurableSpace.comap X mβ] ω =
    P[gA | MeasurableSpace.comap X mβ] ω * P[gB | MeasurableSpace.comap X mβ] ω
  rw [hcondB]
  exact hω

lemma map_sqrt_mul_gaussianReal {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : Ω → ℝ) (hW : Measurable W) (hWlaw : P.map W = gaussianReal 0 1)
    {s : ℝ} (hs : 0 ≤ s) :
    P.map (fun ω => Real.sqrt s * W ω) = gaussianReal 0 ⟨s, hs⟩ := by
  have hmap : P.map (fun ω => Real.sqrt s * W ω) = (P.map W).map (fun x => Real.sqrt s * x) :=
    (Measure.map_map (measurable_const_mul (Real.sqrt s)) hW).symm
  rw [hmap, hWlaw, gaussianReal_map_const_mul]
  simp only [mul_zero, mul_one]
  congr 1
  ext
  simp [Real.sq_sqrt hs]
  rfl

lemma map_add_gaussianReal_of_indepFun {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Z₁ Z₂ : Ω → ℝ)
    (hind : IndepFun Z₁ Z₂ P) (v₁ v₂ : ℝ≥0)
    (h1 : P.map Z₁ = gaussianReal 0 v₁) (h2 : P.map Z₂ = gaussianReal 0 v₂) :
    P.map (Z₁ + Z₂) = gaussianReal 0 (v₁ + v₂) := by
  have h := gaussianReal_add_gaussianReal_of_indepFun hind h1 h2
  simpa only [add_zero] using h

lemma ennreal_sq_mul_inv_sq_mul (c t : ℝ) (hc : 0 < c) (x : ℝ≥0∞) :
    ENNReal.ofReal (c ^ 2) * ((1 / (ENNReal.ofReal (c * t)) ^ 2) * x) =
      (1 / (ENNReal.ofReal t) ^ 2) * x := by
  have hct : ENNReal.ofReal (c * t) = ENNReal.ofReal c * ENNReal.ofReal t :=
    ENNReal.ofReal_mul hc.le
  have hc2 : ENNReal.ofReal (c ^ 2) = ENNReal.ofReal c ^ 2 := by
    rw [sq, sq, ENNReal.ofReal_mul hc.le]
  have hc0 : ENNReal.ofReal c ^ 2 ≠ 0 := pow_ne_zero 2 (ENNReal.ofReal_pos.mpr hc).ne'
  have hctop : ENNReal.ofReal c ^ 2 ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  rw [← mul_assoc, hct, mul_pow, hc2, one_div, one_div,
    ENNReal.mul_inv (Or.inl hc0) (Or.inl hctop), ← mul_assoc,
    ENNReal.mul_inv_cancel hc0 hctop, one_mul]

lemma ennreal_tsub_add_tsub_of_le {a b m₁ m₂ : ℝ≥0∞} (h₁ : m₁ ≤ a) (h₂ : m₂ ≤ b)
    (ha : a ≠ ⊤) (hb : b ≠ ⊤) :
    (a - m₁) + (b - m₂) = (a + b) - (m₁ + m₂) := by
  have hm₁ : m₁ ≠ ⊤ := ne_top_of_le_ne_top ha h₁
  have hm₂ : m₂ ≠ ⊤ := ne_top_of_le_ne_top hb h₂
  have hfin : m₁ + m₂ ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hm₁, hm₂⟩
  refine ENNReal.eq_sub_of_add_eq hfin ?_
  calc (a - m₁) + (b - m₂) + (m₁ + m₂)
    _ = ((a - m₁) + m₁) + ((b - m₂) + m₂) := by ring
    _ = a + b := by rw [tsub_add_cancel_of_le h₁, tsub_add_cancel_of_le h₂]

end FisherInfoIneqM5

open FisherInfoIneqM5

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N₁ N₂ W₁ W₂ X₁ X₂ : Ω → ℝ) (hN₁ : Measurable N₁) (hN₂ : Measurable N₂)
    (hW₁ : Measurable W₁) (hW₂ : Measurable W₂) (hind : iIndepFun ![N₁, N₂, W₁, W₂] P)
    (hW₁law : P.map W₁ = gaussianReal 0 1) (hW₂law : P.map W₂ = gaussianReal 0 1)
    (a b t : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 < t)
    (hX₁ : ∀ ω, X₁ ω = N₁ ω + Real.sqrt (a * t) * W₁ ω)
    (hX₂ : ∀ ω, X₂ ω = N₂ ω + Real.sqrt (b * t) * W₂ ω) :
    ENNReal.ofReal ((a + b) ^ 2) * fisherInfo (P.map (X₁ + X₂)) ≤
      ENNReal.ofReal (a ^ 2) * fisherInfo (P.map X₁) +
      ENNReal.ofReal (b ^ 2) * fisherInfo (P.map X₂) := by
  set Z₁ : Ω → ℝ := fun ω => Real.sqrt (a * t) * W₁ ω
  set Z₂ : Ω → ℝ := fun ω => Real.sqrt (b * t) * W₂ ω
  have hZ₁_meas : Measurable Z₁ := measurable_const.mul hW₁
  have hZ₂_meas : Measurable Z₂ := measurable_const.mul hW₂
  have hX₁_eq : X₁ = N₁ + Z₁ := funext hX₁
  have hX₂_eq : X₂ = N₂ + Z₂ := funext hX₂
  have hX₁_meas : Measurable X₁ := by rw [hX₁_eq]; exact hN₁.add hZ₁_meas
  have hX₂_meas : Measurable X₂ := by rw [hX₂_eq]; exact hN₂.add hZ₂_meas
  have hX12_eq : X₁ + X₂ = (N₁ + N₂) + (Z₁ + Z₂) := by
    ext ω; simp [hX₁ ω, hX₂ ω, Z₁, Z₂]; ring
  have hmeas_fam : ∀ i : Fin 4, Measurable (![N₁, N₂, W₁, W₂] i) := by
    intro i; fin_cases i <;> assumption
  -- Mutual independence consequences
  have hind_N1_W1 : IndepFun N₁ W₁ P := by
    simpa using hind.indepFun (show (0 : Fin 4) ≠ 2 by decide)
  have hind_N2_W2 : IndepFun N₂ W₂ P := by
    simpa using hind.indepFun (show (1 : Fin 4) ≠ 3 by decide)
  have hind_W1_W2 : IndepFun W₁ W₂ P := by
    simpa using hind.indepFun (show (2 : Fin 4) ≠ 3 by decide)
  have hind_N1_Z1 : IndepFun N₁ Z₁ P :=
    hind_N1_W1.comp measurable_id (measurable_const_mul _)
  have hind_N2_Z2 : IndepFun N₂ Z₂ P :=
    hind_N2_W2.comp measurable_id (measurable_const_mul _)
  have hind_Z1_Z2 : IndepFun Z₁ Z₂ P :=
    hind_W1_W2.comp (measurable_const_mul _) (measurable_const_mul _)
  have hind_Nsum_Zsum : IndepFun (N₁ + N₂) (Z₁ + Z₂) P := by
    set S : Finset (Fin 4) := {0, 1}
    set T : Finset (Fin 4) := {2, 3}
    have hdisj : Disjoint S T := by decide
    have hST := hind.indepFun_finset S T hdisj hmeas_fam
    let φ₁ : (S → ℝ) → ℝ := fun f => f ⟨0, by decide⟩ + f ⟨1, by decide⟩
    let φ₂ : (T → ℝ) → ℝ := fun f =>
      Real.sqrt (a * t) * f ⟨2, by decide⟩ + Real.sqrt (b * t) * f ⟨3, by decide⟩
    have hcomp := hST.comp (by fun_prop : Measurable φ₁) (by fun_prop : Measurable φ₂)
    convert hcomp using 1
    · ext ω; simp [φ₁]
    · ext ω; simp [φ₂, Z₁, Z₂]
  -- Gaussian laws of Z₁, Z₂, and Z₁ + Z₂
  have hat : 0 ≤ a * t := mul_nonneg ha ht.le
  have hbt : 0 ≤ b * t := mul_nonneg hb ht.le
  set v₁ : ℝ≥0 := ⟨a * t, hat⟩
  set v₂ : ℝ≥0 := ⟨b * t, hbt⟩
  have hZ₁law : P.map Z₁ = gaussianReal 0 v₁ :=
    map_sqrt_mul_gaussianReal P W₁ hW₁ hW₁law hat
  have hZ₂law : P.map Z₂ = gaussianReal 0 v₂ :=
    map_sqrt_mul_gaussianReal P W₂ hW₂ hW₂law hbt
  have hZ12law : P.map (Z₁ + Z₂) = gaussianReal 0 (v₁ + v₂) :=
    map_add_gaussianReal_of_indepFun P Z₁ Z₂ hind_Z1_Z2 v₁ v₂ hZ₁law hZ₂law
  -- Data processing + MMSE split: mmse P N₁ X₁ + mmse P N₂ X₂ ≤ mmse P (N₁ + N₂) (X₁ + X₂)
  have hM : IsMarkovChain P (N₁ + N₂) (fun ω => (X₁ ω, X₂ ω)) (X₁ + X₂) := by
    have hcomp : X₁ + X₂ = (fun p : ℝ × ℝ => p.1 + p.2) ∘ (fun ω => (X₁ ω, X₂ ω)) := rfl
    rw [hcomp]
    exact isMarkovChain_of_comp P (N₁ + N₂) (fun ω => (X₁ ω, X₂ ω))
      (fun p : ℝ × ℝ => p.1 + p.2) (hN₁.add hN₂) (hX₁_meas.prodMk hX₂_meas)
      (measurable_fst.add measurable_snd)
  have hdp : mmse P (N₁ + N₂) (fun ω => (X₁ ω, X₂ ω)) ≤ mmse P (N₁ + N₂) (X₁ + X₂) :=
    FisherInfoIneq.condVar_data_processing P (N₁ + N₂) (fun ω => (X₁ ω, X₂ ω)) (X₁ + X₂)
      (hN₁.add hN₂) (hX₁_meas.prodMk hX₂_meas) (hX₁_meas.add hX₂_meas) hM
  have hsplit : mmse P (N₁ + N₂) (fun ω => (X₁ ω, X₂ ω)) = mmse P N₁ X₁ + mmse P N₂ X₂ :=
    FisherInfoIneq.mmse_split P N₁ N₂ W₁ W₂ X₁ X₂ hN₁ hN₂ hW₁ hW₂ hind hW₁law hW₂law
      a b t ha hb ht hX₁ hX₂
  have hmmse_ineq : mmse P N₁ X₁ + mmse P N₂ X₂ ≤ mmse P (N₁ + N₂) (X₁ + X₂) :=
    hsplit ▸ hdp
  -- Case split on whether a = 0 and/or b = 0
  rcases ha.eq_or_lt with rfl | ha_pos
  · rcases hb.eq_or_lt with rfl | hb_pos
    · simp
    · -- a = 0, b > 0
      have hv₂_ne : v₂ ≠ 0 := by
        rw [← NNReal.coe_ne_zero]; exact (mul_pos hb_pos ht).ne'
      have hv12_eq : v₁ + v₂ = v₂ := by
        ext; change (0 * t) + (b * t) = b * t; ring
      have hL2 := FisherInfoIneq.lemma_1 P N₂ Z₂ hN₂ hZ₂_meas hind_N2_Z2 v₂ hv₂_ne hZ₂law
      have hL12 := FisherInfoIneq.lemma_1 P (N₁ + N₂) (Z₁ + Z₂) (hN₁.add hN₂)
        (hZ₁_meas.add hZ₂_meas) hind_Nsum_Zsum v₂ hv₂_ne (hv12_eq ▸ hZ12law)
      rw [← hX₂_eq] at hL2
      rw [← hX12_eq] at hL12
      simp only [zero_add, sq, mul_zero, ENNReal.ofReal_zero, zero_mul]
      rw [hL12.2, hL2.2]
      gcongr
      exact le_trans le_add_self hmmse_ineq
  · rcases hb.eq_or_lt with rfl | hb_pos
    · -- a > 0, b = 0
      have hv₁_ne : v₁ ≠ 0 := by
        rw [← NNReal.coe_ne_zero]; exact (mul_pos ha_pos ht).ne'
      have hv12_eq : v₁ + v₂ = v₁ := by
        ext; change (a * t) + (0 * t) = a * t; ring
      have hL1 := FisherInfoIneq.lemma_1 P N₁ Z₁ hN₁ hZ₁_meas hind_N1_Z1 v₁ hv₁_ne hZ₁law
      have hL12 := FisherInfoIneq.lemma_1 P (N₁ + N₂) (Z₁ + Z₂) (hN₁.add hN₂)
        (hZ₁_meas.add hZ₂_meas) hind_Nsum_Zsum v₁ hv₁_ne (hv12_eq ▸ hZ12law)
      rw [← hX₁_eq] at hL1
      rw [← hX12_eq] at hL12
      simp only [add_zero, sq, mul_zero, ENNReal.ofReal_zero, zero_mul]
      rw [hL12.2, hL1.2]
      gcongr
      exact le_trans le_self_add hmmse_ineq
    · -- a > 0, b > 0
      have hv₁_ne : v₁ ≠ 0 := by
        rw [← NNReal.coe_ne_zero]; exact (mul_pos ha_pos ht).ne'
      have hv₂_ne : v₂ ≠ 0 := by
        rw [← NNReal.coe_ne_zero]; exact (mul_pos hb_pos ht).ne'
      have hv12_ne : v₁ + v₂ ≠ 0 := by
        rw [← NNReal.coe_ne_zero]; change (a * t) + (b * t) ≠ 0; positivity
      have hL1 := FisherInfoIneq.lemma_1 P N₁ Z₁ hN₁ hZ₁_meas hind_N1_Z1 v₁ hv₁_ne hZ₁law
      have hL2 := FisherInfoIneq.lemma_1 P N₂ Z₂ hN₂ hZ₂_meas hind_N2_Z2 v₂ hv₂_ne hZ₂law
      have hL12 := FisherInfoIneq.lemma_1 P (N₁ + N₂) (Z₁ + Z₂) (hN₁.add hN₂)
        (hZ₁_meas.add hZ₂_meas) hind_Nsum_Zsum (v₁ + v₂) hv12_ne hZ12law
      rw [← hX₁_eq] at hL1
      rw [← hX₂_eq] at hL2
      rw [← hX12_eq] at hL12
      have hv₁_coe : (v₁ : ℝ≥0∞) = ENNReal.ofReal (a * t) := by
        rw [ENNReal.ofReal_eq_coe_nnreal hat]; rfl
      have hv₂_coe : (v₂ : ℝ≥0∞) = ENNReal.ofReal (b * t) := by
        rw [ENNReal.ofReal_eq_coe_nnreal hbt]; rfl
      have hv12_coe : ((v₁ + v₂ : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal ((a + b) * t) := by
        rw [ENNReal.ofReal_eq_coe_nnreal (by positivity)]
        congr 1; ext; change (a * t) + (b * t) = (a + b) * t; ring
      rw [hL1.2, hL2.2, hL12.2, hv₁_coe, hv₂_coe, hv12_coe]
      rw [ennreal_sq_mul_inv_sq_mul a t ha_pos,
          ennreal_sq_mul_inv_sq_mul b t hb_pos,
          ennreal_sq_mul_inv_sq_mul (a + b) t (by linarith),
          ← mul_add]
      have hsum_v : ENNReal.ofReal ((a + b) * t) =
          ENNReal.ofReal (a * t) + ENNReal.ofReal (b * t) := by
        rw [add_mul, ENNReal.ofReal_add hat hbt]
      rw [hsum_v, ennreal_tsub_add_tsub_of_le (hv₁_coe ▸ hL1.1) (hv₂_coe ▸ hL2.1)
        ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top]
      gcongr
