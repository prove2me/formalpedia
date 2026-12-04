-- Prove2me | solution 1 for QuantumSepPoly.Frobenius.lemma_5_4
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-03T19:37:39.104083+00:00
-- url     : https://prove2.me/submissions/9a06d169-878d-4723-b894-3f9fe4b0b570

import Definitions.hex_2e.hex_7c.Def_QuantumSepPoly_Frobenius_CSPReduction
set_option autoImplicit false
set_option maxHeartbeats 1000000

open scoped BigOperators
open QuantumSepPoly.Frobenius

namespace L54Aux


open scoped BigOperators

lemma diskClip_norm_le {κ : ℝ} (hκ : 0 ≤ κ) (z : ℂ) : ‖diskClip κ z‖ ≤ κ := by
  classical
  unfold diskClip
  split_ifs with h
  · exact h
  · have hgt : κ < ‖z‖ := not_le.mp h
    have hne : ‖z‖ ≠ 0 := ne_of_gt (lt_of_le_of_lt hκ hgt)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hκ (norm_nonneg z)),
      div_mul_cancel₀ _ hne]

lemma mem_diskGrid_norm_le {κ ε : ℝ} (hκ : 0 ≤ κ) {w : ℂ} (hw : w ∈ diskGrid κ ε) :
    ‖w‖ ≤ κ := by
  classical
  unfold diskGrid at hw
  dsimp only at hw
  rw [List.mem_flatMap] at hw
  obtain ⟨a, -, hw⟩ := hw
  rw [List.mem_map] at hw
  obtain ⟨b, -, rfl⟩ := hw
  exact diskClip_norm_le hκ _

lemma mem_diskNet_norm_le {κ ε : ℝ} (hκ : 0 ≤ κ) {w : ℂ} (hw : w ∈ diskNet κ ε) :
    ‖w‖ ≤ κ := by
  classical
  unfold diskNet at hw
  rw [List.mem_toFinset] at hw
  exact mem_diskGrid_norm_le hκ hw

lemma norm_le_maxEntry {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ) (i j : ι) :
    ‖M i j‖ ≤ maxEntry M := by
  classical
  rw [maxEntry]
  exact Finset.le_sup' (fun a : Option (ι × ι) => match a with
    | none => 0
    | some (i, j) => ‖M i j‖) (Finset.mem_univ (some (i, j)))

lemma maxEntry_nonneg {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ) :
    (0:ℝ) ≤ maxEntry M := by
  classical
  rw [maxEntry]
  exact Finset.le_sup' (fun a : Option (ι × ι) => match a with
    | none => 0
    | some (i, j) => ‖M i j‖) (Finset.mem_univ none)

end L54Aux

open L54Aux

/-- Lemma 5.4, p.20. Bounds are proved for the explicit predicate, not assumed
in the definition of the reduction. All four argument slots are independently bounded. -/
theorem solution (d : ℕ) (hd : 0 < d) (D : Bip d) (η : ℝ) (hη : 0 < η) (hη1 : η < 1)
    (t : Fin 4 → Fin d) (z : Fin 4 → ReductionSymbol (reductionGamma D) η) :
    reductionPredicate D η t (fun i => (z i).val) ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  have hγ0 : 0 ≤ reductionGamma D := by
    unfold reductionGamma; exact mul_nonneg (by positivity) (maxEntry_nonneg D)
  have hσ1 : (1:ℝ) ≤ sigmaParam (reductionGamma D) (η/4) := le_max_left _ _
  have hκ0 : 0 ≤ discKappa (reductionGamma D) η := by
    unfold discKappa kappaParam
    exact mul_nonneg (Real.sqrt_nonneg 2) (by linarith)
  have hκ2 : (2:ℝ) ≤ discKappa (reductionGamma D) η := by
    unfold discKappa kappaParam
    have h2 : (1:ℝ) ≤ Real.sqrt 2 := by
      have h : Real.sqrt 1 ≤ Real.sqrt 2 := Real.sqrt_le_sqrt (by norm_num)
      simpa using h
    nlinarith
  have hG2 : (0:ℝ) ≤ (reductionGamma D)^2 := by positivity
  have hlampos : (0:ℝ) ≤ discLambda (reductionGamma D) η := by
    unfold discLambda
    have hnum : (0:ℝ) ≤ (reductionGamma D)^2 + (reductionGamma D)^2 *
        (discKappa (reductionGamma D) η)^4 := by positivity
    have hdiv : (0:ℝ) ≤ ((reductionGamma D)^2 + (reductionGamma D)^2 *
        (discKappa (reductionGamma D) η)^4) / η := div_nonneg hnum (le_of_lt hη)
    linarith
  have hS1 : (1:ℝ) ≤ cspScale (reductionGamma D) η := by
    unfold cspScale
    have h1 : (0:ℝ) ≤ reductionGamma D * (discKappa (reductionGamma D) η)^4 :=
      mul_nonneg hγ0 (by positivity)
    have h2 : (0:ℝ) ≤ 2 * discLambda (reductionGamma D) η *
        ((discKappa (reductionGamma D) η)^2+1)^2 :=
      mul_nonneg (mul_nonneg (by norm_num) hlampos) (by positivity)
    linarith
  set κ := discKappa (reductionGamma D) η with hκ
  set lam := discLambda (reductionGamma D) η with hlam
  set S := cspScale (reductionGamma D) η with hS
  set A : ℝ := ((d:ℂ)^2 * D (t 0, t 2) (t 1, t 3) * star (z 0).val.1 * (z 1).val.1
      * star (z 2).val.2 * (z 3).val.2).re with hA
  set L1 : ℝ := lam * (‖(z 0).val.1‖^2 - 1) * (‖(z 1).val.1‖^2 - 1) with hL1
  set L2 : ℝ := lam * (‖(z 2).val.2‖^2 - 1) * (‖(z 3).val.2‖^2 - 1) with hL2
  set N : ℝ := A - L1 - L2 with hN
  have hcomp : ∀ i : Fin 4, ‖(z i).val.1‖ ≤ κ ∧ ‖(z i).val.2‖ ≤ κ := by
    intro i
    have hp := (z i).property
    exact ⟨mem_diskNet_norm_le (κ := κ) hκ0 hp.1, mem_diskNet_norm_le (κ := κ) hκ0 hp.2⟩
  obtain ⟨ha, hb⟩ := hcomp 0
  obtain ⟨hc, hd'⟩ := hcomp 1
  obtain ⟨he, hf⟩ := hcomp 2
  obtain ⟨hg, hh⟩ := hcomp 3
  have hpred : reductionPredicate D η t (fun i => (z i).val) = 1/2 + N / (2*S) := by
    simp only [reductionPredicate, ← hA, ← hL1, ← hL2, ← hN, ← hlam, ← hS]
  have hmain : |A| ≤ reductionGamma D * κ^4 := by
    rw [hA]
    have hD : ‖D (t 0, t 2) (t 1, t 3)‖ ≤ maxEntry D := norm_le_maxEntry D _ _
    have hDnn : (0:ℝ) ≤ ‖D (t 0, t 2) (t 1, t 3)‖ := norm_nonneg _
    have hdc : ‖(d:ℂ)‖ = (d:ℝ) := by simp
    have h2 : ‖(d:ℂ)^2 * D (t 0, t 2) (t 1, t 3) * star (z 0).val.1 * (z 1).val.1
        * star (z 2).val.2 * (z 3).val.2‖
        = (d:ℝ)^2 * ‖D (t 0, t 2) (t 1, t 3)‖ * ‖(z 0).val.1‖ * ‖(z 1).val.1‖
          * ‖(z 2).val.2‖ * ‖(z 3).val.2‖ := by
      rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_star, norm_star,
        norm_pow, hdc]
    have h4 : ‖(z 0).val.1‖ * ‖(z 1).val.1‖ * ‖(z 2).val.2‖ * ‖(z 3).val.2‖ ≤ κ^4 := by
      have hA' : ‖(z 0).val.1‖ * ‖(z 1).val.1‖ ≤ κ * κ :=
        mul_le_mul ha hc (norm_nonneg _) hκ0
      have hB' : ‖(z 2).val.2‖ * ‖(z 3).val.2‖ ≤ κ * κ :=
        mul_le_mul hf hh (norm_nonneg _) hκ0
      have hAnn : (0:ℝ) ≤ ‖(z 0).val.1‖ * ‖(z 1).val.1‖ := by positivity
      have hBnn : (0:ℝ) ≤ ‖(z 2).val.2‖ * ‖(z 3).val.2‖ := by positivity
      calc ‖(z 0).val.1‖ * ‖(z 1).val.1‖ * ‖(z 2).val.2‖ * ‖(z 3).val.2‖
          = (‖(z 0).val.1‖ * ‖(z 1).val.1‖) * (‖(z 2).val.2‖ * ‖(z 3).val.2‖) := by ring
        _ ≤ (κ * κ) * (κ * κ) := mul_le_mul hA' hB' hBnn (by positivity)
        _ = κ^4 := by ring
    have hcast : (d:ℝ)^2 * ‖D (t 0, t 2) (t 1, t 3)‖ ≤ reductionGamma D := by
      unfold reductionGamma
      nlinarith [hD, hDnn, hG2]
    have hstep : (d:ℝ)^2 * ‖D (t 0, t 2) (t 1, t 3)‖ * ‖(z 0).val.1‖ * ‖(z 1).val.1‖
        * ‖(z 2).val.2‖ * ‖(z 3).val.2‖ ≤ reductionGamma D * κ^4 := by
      calc (d:ℝ)^2 * ‖D (t 0, t 2) (t 1, t 3)‖ * ‖(z 0).val.1‖ * ‖(z 1).val.1‖
            * ‖(z 2).val.2‖ * ‖(z 3).val.2‖
          = ((d:ℝ)^2 * ‖D (t 0, t 2) (t 1, t 3)‖)
            * (‖(z 0).val.1‖ * ‖(z 1).val.1‖ * ‖(z 2).val.2‖ * ‖(z 3).val.2‖) := by ring
        _ ≤ reductionGamma D * κ^4 := mul_le_mul hcast h4 (by positivity) hγ0
    have h1 : |((d:ℂ)^2 * D (t 0, t 2) (t 1, t 3) * star (z 0).val.1 * (z 1).val.1
        * star (z 2).val.2 * (z 3).val.2).re|
        ≤ ‖(d:ℂ)^2 * D (t 0, t 2) (t 1, t 3) * star (z 0).val.1 * (z 1).val.1
        * star (z 2).val.2 * (z 3).val.2‖ := Complex.abs_re_le_norm _
    linarith [h1, hstep, h2]
  have hquad : ∀ (a b : ℂ), ‖a‖ ≤ κ → ‖b‖ ≤ κ →
      |(‖a‖^2 - 1) * (‖b‖^2 - 1)| ≤ (κ^2+1)^2 := by
    intro a b hA' hB'
    have hAn : (0:ℝ) ≤ ‖a‖ := norm_nonneg a
    have hBn : (0:ℝ) ≤ ‖b‖ := norm_nonneg b
    have h1 : |‖a‖^2 - 1| ≤ κ^2 + 1 := by
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (‖a‖), hκ0, hAn, hA']
    have h2 : |‖b‖^2 - 1| ≤ κ^2 + 1 := by
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (‖b‖), hκ0, hBn, hB']
    have hK : (0:ℝ) ≤ κ^2 + 1 := by nlinarith [sq_nonneg κ]
    calc |(‖a‖^2 - 1) * (‖b‖^2 - 1)| = |‖a‖^2 - 1| * |‖b‖^2 - 1| := abs_mul _ _
      _ ≤ (κ^2+1) * (κ^2+1) := mul_le_mul h1 h2 (abs_nonneg _) hK
      _ = (κ^2+1)^2 := by ring
  have hLam1 : |L1| ≤ lam * (κ^2+1)^2 := by
    have hq : |((‖(z 0).val.1‖^2 - 1) * (‖(z 1).val.1‖^2 - 1))| ≤ (κ^2+1)^2 :=
      hquad _ _ ha hc
    have e1 : L1 = lam * ((‖(z 0).val.1‖^2 - 1) * (‖(z 1).val.1‖^2 - 1)) := by
      rw [hL1]; ring
    rw [e1, abs_mul, abs_of_nonneg hlampos]
    exact mul_le_mul_of_nonneg_left hq hlampos
  have hLam2 : |L2| ≤ lam * (κ^2+1)^2 := by
    have hq : |((‖(z 2).val.2‖^2 - 1) * (‖(z 3).val.2‖^2 - 1))| ≤ (κ^2+1)^2 :=
      hquad _ _ hf hh
    have e1 : L2 = lam * ((‖(z 2).val.2‖^2 - 1) * (‖(z 3).val.2‖^2 - 1)) := by
      rw [hL2]; ring
    rw [e1, abs_mul, abs_of_nonneg hlampos]
    exact mul_le_mul_of_nonneg_left hq hlampos
  have hSdec : S = reductionGamma D * κ^4 + 2 * lam * (κ^2+1)^2 + 1 := by
    rw [hS, hκ, hlam]; unfold cspScale; ring
  have hNabs : |N| ≤ reductionGamma D * κ^4 + 2 * lam * (κ^2+1)^2 := by
    have h1 := abs_le.mp hmain
    have h2 := abs_le.mp hLam1
    have h3 := abs_le.mp hLam2
    rw [hN, abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
  have hSpos : (0:ℝ) < S := by rw [hS]; linarith [hS1]
  have hNupper : N ≤ S - 1 := by
    have h := abs_le.mp hNabs
    rw [hSdec]; linarith [h.2]
  have hNlower : 1 - S ≤ N := by
    have h := abs_le.mp hNabs
    rw [hSdec]; linarith [h.1]
  have hmem : (1/2 + N / (2*S)) ∈ Set.Icc (0:ℝ) 1 := by
    rw [Set.mem_Icc]
    constructor
    · have e : (1:ℝ)/2 + N / (2*S) = (S + N) / (2*S) := by
        field_simp
      rw [e]
      exact div_nonneg (by linarith) (by positivity)
    · have h2S : (0:ℝ) < 2*S := by linarith
      have h' : N / (2*S) ≤ 1/2 := by
        rw [div_le_iff₀ h2S]
        linarith
      linarith
  have hfin : reductionPredicate D η t (fun i => (z i).val) ∈ Set.Icc (0:ℝ) 1 := by
    rw [hpred]
    exact hmem
  exact hfin
