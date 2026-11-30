-- Prove2me | solution 1 for MMSImpossibility.Goods.theorem_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T03:30:11.017013+00:00
-- url     : https://prove2.me/submissions/9ef90f07-1c71-4bf6-9790-500873b8b9a4

import Mathlib
import Definitions.hex_43.hex_df.Def_MMSImpossibility_Goods_Setting
import Theorems.hex_cf.hex_76.Thm_MMSImpossibility_Goods_lemma_5
import Theorems.hex_30.hex_3b.Thm_MMSImpossibility_Goods_construction_facts
import Theorems.hex_cb.hex_80.Thm_MMSImpossibility_Goods_lemma_6
import Theorems.hex_dc.hex_93.Thm_MMSImpossibility_Goods_proposition_8
import Theorems.hex_d8.hex_ba.Thm_MMSImpossibility_Goods_numeric_estimate

open MMSImpossibility.Goods LittleCharity.MMS

theorem solution (n : ℕ) (hn : 2 ^ 16 ≤ n) :
    (∃ v : Fin n → Finset (Fin (n + 5 * (8 * Nat.clog 2 n))) → ℝ,
      IsAdditive v ∧
      (∀ i, mms (v i) n Finset.univ = v i Finset.univ / n) ∧
      (∀ i, 0 < mms (v i) n Finset.univ) ∧
      ∀ A : Fin (n + 5 * (8 * Nat.clog 2 n)) → Fin n, ∃ i,
        v i (bundle A i) <
          (1 - 1 / (400000 * Real.logb 2 n ^ 2)) * mms (v i) n Finset.univ) ∧
    alphaMMS n ≤ 1 - 1 / (400000 * Real.logb 2 n ^ 2) := by
  -- the code
  have hclog : 16 ≤ Nat.clog 2 n := by
    have := Nat.clog_mono_right 2 hn
    rwa [Nat.clog_pow 2 16 (by norm_num)] at this
  have hk128 : 128 ≤ kOf n := by unfold kOf; omega
  obtain ⟨C, hCL, hCcard, hCdist⟩ := lemma_5 (kOf n) hk128 ⟨Nat.clog 2 n, by unfold kOf; ring⟩
  have hnC : n ≤ C.card := by
    have h1 : kOf n / 8 = Nat.clog 2 n := by unfold kOf; omega
    rw [h1] at hCcard
    exact (Nat.le_pow_clog (by norm_num) n).trans hCcard
  let σ : Fin n → (Fin (kOf n) → Fin 2) := fun i => (C.equivFin.symm ⟨i.val, by omega⟩).val
  have hσC : ∀ i, σ i ∈ C := fun i => (C.equivFin.symm _).property
  have hσinj : Function.Injective σ := by
    intro i j h
    have h' := Subtype.ext h
    have := C.equivFin.symm.injective h'
    exact Fin.ext (by simpa using this)
  have hσ : ∀ i, σ i ∈ balancedWords (kOf n) := fun i => hCL (hσC i)
  have hdist : ∀ i j, i ≠ j → kOf n ≤ 4 * hammingDist (σ i) (σ j) :=
    fun i j hij => hCdist _ (hσC i) _ (hσC j) (fun h => hij (hσinj h))
  -- the instance
  let v := valuation n σ
  have hmu_pos : 0 < mu (kOf n) := by
    have := (construction_facts n hn (σ ⟨0, by omega⟩) (hσ _)).2.2.2.2.2.2.2
    rw [this]; have : (0 : ℝ) < kOf n := by exact_mod_cast (by omega : 0 < kOf n)
    positivity
  have hmms : ∀ i, mms (v i) n Finset.univ = mu (kOf n) := fun i => lemma_6 n hn σ hσ i
  have hadd : IsAdditive v := by
    refine ⟨fun i S => ?_, fun i S => ?_⟩
    · show valuation n σ i S = ∑ g ∈ S, valuation n σ i {g}
      unfold valuation
      simp
    · show 0 ≤ valuation n σ i S
      unfold valuation
      refine Finset.sum_nonneg fun g _ => ?_
      obtain ⟨z, hz, hz'⟩ := (construction_facts n hn (σ i) (hσ i)).2.2.2.2.2.1 g
      rw [hz']; exact_mod_cast hz.le
  have hprop : ∀ i, v i Finset.univ / n = mu (kOf n) := fun i =>
    (construction_facts n hn (σ i) (hσ i)).2.2.2.2.2.2.1
  have hL := numeric_estimate n hn
  set L := Real.logb 2 n
  set ε : ℝ := 1 / (400000 * L ^ 2) with hε
  have hkpos : (0 : ℝ) < kOf n := by exact_mod_cast (by omega : 0 < kOf n)
  have key : mu (kOf n) - (kOf n : ℝ) / 24 ≤ (1 - ε) * mu (kOf n) := by
    have hmu := (construction_facts n hn (σ ⟨0, by omega⟩) (hσ _)).2.2.2.2.2.2.2
    have h1 : ε ≤ ((kOf n : ℝ) / 24) / (204 * (kOf n : ℝ) ^ 3) := by
      rw [hL.1]; exact (hL.2.2.2.le.trans hL.2.2.1)
    rw [hmu] at hmu_pos ⊢
    have h2 : ε * (204 * (kOf n : ℝ) ^ 3) ≤ (kOf n : ℝ) / 24 := by
      rwa [le_div_iff₀ hmu_pos] at h1
    nlinarith
  have hbad : ∀ A : Fin (n + 5 * kOf n) → Fin n, ∃ i,
      v i (bundle A i) < (1 - ε) * mms (v i) n Finset.univ := by
    intro A
    obtain ⟨i, hi⟩ := proposition_8 n hn σ hσ hdist A
    exact ⟨i, by rw [hmms i]; linarith⟩
  have hNe : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  refine ⟨⟨v, hadd, fun i => (hmms i).trans (hprop i).symm, fun i => (hmms i).symm ▸ hmu_pos,
    hbad⟩, ?_⟩
  -- the bound on α
  have hmem : bestRatio v ∈ {r : ℝ | ∃ (m : ℕ) (v : Fin n → Finset (Fin m) → ℝ),
      IsAdmissibleInstance v ∧ r = bestRatio v} :=
    ⟨_, v, ⟨hadd, fun i => (hmms i).symm ▸ hmu_pos⟩, rfl⟩
  have hbdd : BddBelow {r : ℝ | ∃ (m : ℕ) (v : Fin n → Finset (Fin m) → ℝ),
      IsAdmissibleInstance v ∧ r = bestRatio v} := by
    refine ⟨0, ?_⟩
    rintro r ⟨m, w, ⟨hw, hwpos⟩, rfl⟩
    unfold bestRatio
    have : Nonempty (Fin m → Fin n) := ⟨fun _ => ⟨0, by omega⟩⟩
    refine le_ciSup_of_le (Finite.bddAbove_range _) (fun _ => ⟨0, by omega⟩) ?_
    refine le_ciInf fun i => div_nonneg (hw.2 i _) (hwpos i).le
  refine (csInf_le hbdd hmem).trans ?_
  unfold bestRatio
  refine ciSup_le fun A => ?_
  obtain ⟨i, hi⟩ := hbad A
  refine (ciInf_le (Finite.bddBelow_range _) i).trans ?_
  have hm : 0 < mms (v i) n Finset.univ := (hmms i).symm ▸ hmu_pos
  rw [div_le_iff₀ hm]
  exact hi.le
