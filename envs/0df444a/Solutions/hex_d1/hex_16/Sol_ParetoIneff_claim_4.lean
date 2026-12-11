-- Prove2me | solution 1 for ParetoIneff.claim_4
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-11T17:20:35.248917+00:00
-- url     : https://prove2.me/submissions/d007cc88-977e-45ca-8894-864d757f1073

import Mathlib
import Definitions.hex_19.hex_18.Def_ParetoIneff_Mech_HasEquilibria
import Definitions.hex_65.hex_ad.Def_ParetoIneff_Mech_PoA
import Definitions.hex_c9.hex_c6.Def_ParetoIneff_Mech_IsComponents
import Definitions.hex_a2.hex_2c.Def_ParetoIneff_SingleTaskMech_IsAnonymous
import Definitions.hex_4e.hex_19.Def_ParetoIneff_IsDummyList
import Definitions.hex_71.hex_82.Def_ParetoIneff_IsCanonical
import Definitions.hex_8c.hex_38.Def_ParetoIneff_IsWellBehaved

open NNReal ParetoIneff

private lemma canonical_injective {n : ℕ} {α : ℝ} (hα : 1 < α)
    {d : Fin (n - 2) → ℝ≥0} (hd : IsDummyList α d)
    {v : Fin n → ℝ≥0} {fast slow : Fin n} (hv : IsCanonical α d v fast slow) :
    Function.Injective v := by
  rcases hv with ⟨hfs, hv_fast, hv_slow, e, he⟩
  have hn2 : 2 ≤ n := by
    have htwo : 2 ≤ Fintype.card (Fin n) := Fintype.one_lt_card_iff.mpr ⟨fast, slow, hfs⟩
    rw [Fintype.card_fin] at htwo
    exact htwo
  have hn1_ge : (1 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    linarith
  have hd_gt_alpha : ∀ k : Fin (n - 2), α < (d k : ℝ) := by
    intro k
    have h := hd.2 k
    have h1 : 1 < ((n : ℝ) - 1) * α + 1 := by nlinarith
    nlinarith
  have h1_lt_alpha : (1 : ℝ) < (v slow : ℝ) := by
    rw [hv_slow, Real.coe_toNNReal α (by linarith)]
    exact hα
  intro i₁ i₂ hveq
  have hveq' : (v i₁ : ℝ) = (v i₂ : ℝ) := congrArg (fun x : ℝ≥0 => (x : ℝ)) hveq
  by_cases h1f : i₁ = fast
  · by_cases h2f : i₂ = fast
    · exact h1f.trans h2f.symm
    · by_cases h2s : i₂ = slow
      · rw [h1f, h2s, hv_fast] at hveq'
        simp only [NNReal.coe_one] at hveq'
        linarith
      · let k₂ := e.symm ⟨i₂, h2f, h2s⟩
        have hv2 : v i₂ = d k₂ := by
          have : (e k₂ : Fin n) = i₂ := by simp [k₂]
          rw [← this]; exact he k₂
        rw [h1f, hv_fast, hv2] at hveq'
        simp only [NNReal.coe_one] at hveq'
        have := hd_gt_alpha k₂
        linarith
  · by_cases h1s : i₁ = slow
    · by_cases h2f : i₂ = fast
      · rw [h1s, h2f, hv_fast] at hveq'
        simp only [NNReal.coe_one] at hveq'
        linarith
      · by_cases h2s : i₂ = slow
        · exact h1s.trans h2s.symm
        · let k₂ := e.symm ⟨i₂, h2f, h2s⟩
          have hv2 : v i₂ = d k₂ := by
            have : (e k₂ : Fin n) = i₂ := by simp [k₂]
            rw [← this]; exact he k₂
          rw [h1s, hv_slow, hv2, Real.coe_toNNReal α (by linarith)] at hveq'
          have := hd_gt_alpha k₂
          linarith
    · let k₁ := e.symm ⟨i₁, h1f, h1s⟩
      have hv1 : v i₁ = d k₁ := by
        have : (e k₁ : Fin n) = i₁ := by simp [k₁]
        rw [← this]; exact he k₁
      by_cases h2f : i₂ = fast
      · rw [hv1, h2f, hv_fast] at hveq'
        simp only [NNReal.coe_one] at hveq'
        have := hd_gt_alpha k₁
        linarith
      · by_cases h2s : i₂ = slow
        · rw [hv1, h2s, hv_slow, Real.coe_toNNReal α (by linarith)] at hveq'
          have := hd_gt_alpha k₁
          linarith
        · let k₂ := e.symm ⟨i₂, h2f, h2s⟩
          have hv2 : v i₂ = d k₂ := by
            have : (e k₂ : Fin n) = i₂ := by simp [k₂]
            rw [← this]; exact he k₂
          rw [hv1, hv2] at hveq
          have hk : k₁ = k₂ := hd.1 hveq
          have hsub : (⟨i₁, h1f, h1s⟩ : {i : Fin n // i ≠ fast ∧ i ≠ slow}) = ⟨i₂, h2f, h2s⟩ :=
            e.symm.injective hk
          exact congrArg Subtype.val hsub

private noncomputable def canonicalPerm {n : ℕ} {α : ℝ} {d : Fin (n - 2) → ℝ≥0}
    {v₀ v : Fin n → ℝ≥0} {fast₀ slow₀ fast slow : Fin n}
    (hv₀ : IsCanonical α d v₀ fast₀ slow₀) (hv : IsCanonical α d v fast slow) :
    Equiv.Perm (Fin n) := by
  classical
  have hfs₀ := hv₀.1
  have hfs := hv.1
  let e₀ := hv₀.2.2.2.choose
  let e := hv.2.2.2.choose
  refine
    { toFun := fun i =>
        if h1 : i = fast₀ then fast
        else if h2 : i = slow₀ then slow
        else (e (e₀.symm ⟨i, h1, h2⟩)).1
      invFun := fun i =>
        if h1 : i = fast then fast₀
        else if h2 : i = slow then slow₀
        else (e₀ (e.symm ⟨i, h1, h2⟩)).1
      left_inv := ?_
      right_inv := ?_ }
  · intro i
    by_cases h1 : i = fast₀
    · simp [h1]
    · by_cases h2 : i = slow₀
      · simp [h1, h2, hfs.symm, hfs₀.symm]
      · have hne1 : (e (e₀.symm ⟨i, h1, h2⟩)).1 ≠ fast := (e _).2.1
        have hne2 : (e (e₀.symm ⟨i, h1, h2⟩)).1 ≠ slow := (e _).2.2
        simp [h1, h2, hne1, hne2]
  · intro i
    by_cases h1 : i = fast
    · simp [h1]
    · by_cases h2 : i = slow
      · simp [h1, h2, hfs₀.symm, hfs.symm]
      · have hne1 : (e₀ (e.symm ⟨i, h1, h2⟩)).1 ≠ fast₀ := (e₀ _).2.1
        have hne2 : (e₀ (e.symm ⟨i, h1, h2⟩)).1 ≠ slow₀ := (e₀ _).2.2
        simp [h1, h2, hne1, hne2]

theorem solution {n : ℕ} (α : ℝ) (hα : 1 < α) (M : Mech n) (hM : M.HasEquilibria)
    (hPoA : M.PoA < ENNReal.ofReal (((n : ℝ) - 1) * α + 1))
    (m : ℕ) (A : Fin m → SingleTaskMech n) (hA : M.IsComponents m A)
    (d : Fin (n - 2) → ℝ≥0) (hd : IsDummyList α d) (j : Fin m) (hanon : (A j).IsAnonymous)
    (h : ∃ (v : Fin n → ℝ≥0) (fast slow : Fin n), IsCanonical α d v fast slow ∧
      ∀ s : Fin n → ℝ≥0, (A j).IsEq v s → (A j).alloc s = fast) :
    IsWellBehaved α d (A j) := by
  rcases h with ⟨v₀, fast₀, slow₀, hv₀, hall₀⟩
  intro v fast slow hv s hs
  have hv_inj : Function.Injective v := canonical_injective hα hd hv
  let π : Equiv.Perm (Fin n) := canonicalPerm hv₀ hv
  have hπ_fast : π fast₀ = fast := by
    simp [π, canonicalPerm]
  have hcomp : v ∘ π = v₀ := by
    ext i
    simp only [Function.comp_apply, π, canonicalPerm, Equiv.coe_fn_mk]
    by_cases h1 : i = fast₀
    · simp [h1, hv.2.1, hv₀.2.1]
    · by_cases h2 : i = slow₀
      · simp [h1, h2, hv₀.1.symm, hv.2.2.1, hv₀.2.2.1]
      · simp only [dif_neg h1, dif_neg h2]
        have he := hv.2.2.2.choose_spec
        have he₀ := hv₀.2.2.2.choose_spec
        rw [he]
        have hval := he₀ (hv₀.2.2.2.choose.symm ⟨i, h1, h2⟩)
        simpa using hval.symm
  obtain ⟨s', hs'_eq, hs'_alloc⟩ := hanon v hv_inj π s hs
  rw [hcomp] at hs'_eq
  have hwin₀ : (A j).alloc s' = fast₀ := hall₀ s' hs'_eq
  have hsymm : π.symm ((A j).alloc s) = fast₀ := hs'_alloc.symm.trans hwin₀
  have := congrArg π hsymm
  simpa [hπ_fast] using this
