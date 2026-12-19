-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_affine_minimal_price_on_piece
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T22:02:16.84636+00:00
-- url     : https://prove2.me/submissions/291dca17-4dc5-4262-bdb9-92fee0160e80

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_75.hex_07.Def_CarbonPricingTraffic_PiecewiseAffine
import Theorems.hex_58.hex_4a.Thm_CarbonPricingTraffic_section_7_affine_curve_piecewise_affine
import Theorems.hex_a3.hex_27.Thm_CarbonPricingTraffic_section_7_affine_emission_price_sensitivity

namespace CarbonPricingTraffic.MPR

lemma G1_affine (N : Inst) (g0 : N.Path → ℝ) (x : ℝ → N.Flow) (I : Set ℝ)
    (h : AffineOnSet x I) : ∃ c d : ℝ, ∀ s ∈ I, N.G1 g0 (x s) = c + s * d := by
  obtain ⟨α, β, hαβ⟩ := h
  refine ⟨∑ p, g0 p * α p, ∑ p, g0 p * β p, fun s hs => ?_⟩
  rw [hαβ s hs]
  simp only [Inst.G1, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
    Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro p _
  ring

end CarbonPricingTraffic.MPR

open CarbonPricingTraffic in
theorem solution (N : Inst) (A : N.Path → N.Path → ℝ) (b : N.Path → ℝ) (g0 : N.Path → ℝ)
    (hA : ∀ z : N.Flow, z ≠ 0 → 0 < ∑ p, z p * ∑ q, A p q * z q) :
    let τ : N.Flow → N.Flow := fun x p => ∑ q, A p q * x q + b p
    ∃ xf : ℝ → N.Flow, (∀ (l : ℝ) (y : N.Flow), y ∈ N.WE1 τ g0 l ↔ y = xf l) ∧
      ∃ n : ℕ, n ≤ 2 * 2 ^ Fintype.card N.Path ∧ ∃ t : Fin (n + 1) → ℝ, t 0 = 0 ∧ StrictMono t ∧
        (∀ k : Fin n, AffineOnSet xf (Set.Icc (t k.castSucc) (t k.succ))) ∧
        AffineOnSet xf (Set.Ici (t (Fin.last n))) ∧
        ∀ B : ℝ, (∃ l, 0 ≤ l ∧ N.G1 g0 (xf l) ≤ B) →
          ∃ ls : ℝ, 0 ≤ ls ∧ N.G1 g0 (xf ls) ≤ B ∧
            (∀ l, 0 ≤ l → N.G1 g0 (xf l) ≤ B → ls ≤ l) ∧
            (ls = 0 ∨
              (∃ k : Fin n, t k.castSucc < ls ∧ ls ≤ t k.succ ∧
                B < N.G1 g0 (xf (t k.castSucc)) ∧ N.G1 g0 (xf (t k.succ)) ≤ B ∧
                ls = t k.castSucc + (N.G1 g0 (xf (t k.castSucc)) - B) * (t k.succ - t k.castSucc) /
                  (N.G1 g0 (xf (t k.castSucc)) - N.G1 g0 (xf (t k.succ)))) ∨
              (t (Fin.last n) < ls ∧ B < N.G1 g0 (xf (t (Fin.last n))) ∧
                ls = t (Fin.last n) + (N.G1 g0 (xf (t (Fin.last n))) - B) /
                  (N.G1 g0 (xf (t (Fin.last n))) - N.G1 g0 (xf (t (Fin.last n) + 1))))) := by
  intro τ
  obtain ⟨xf, hu, n, hn, hcont, t, ht0, htm, hpc, htl⟩ :=
    section_7_affine_curve_piecewise_affine N A b g0 hA
  obtain ⟨m, -, hsens⟩ := section_7_affine_emission_price_sensitivity N A b g0 hA
  refine ⟨xf, hu, n, hn, t, ht0, htm, hpc, htl, ?_⟩
  intro B ⟨l₀, hl₀, hBl₀⟩
  set Γ : ℝ → ℝ := fun l => N.G1 g0 (xf l) with hΓ
  have hmem : ∀ l, xf l ∈ N.WE1 τ g0 l := fun l => (hu l (xf l)).mpr rfl
  have anti : ∀ l₁ l₂, l₁ ≤ l₂ → Γ l₂ ≤ Γ l₁ := fun l₁ l₂ h =>
    (hsens l₁ l₂ h (xf l₁) (hmem l₁) (xf l₂) (hmem l₂)).1
  have hGc : ContinuousOn Γ (Set.Ici 0) := by
    have : Continuous (fun x : N.Flow => N.G1 g0 x) := by
      unfold Inst.G1
      exact continuous_finsetSum _ fun p _ => continuous_const.mul (continuous_apply p)
    exact this.comp_continuousOn hcont
  set T : Set ℝ := Set.Ici 0 ∩ Γ ⁻¹' Set.Iic B with hT
  have hTc : IsClosed T := hGc.preimage_isClosed_of_isClosed isClosed_Ici isClosed_Iic
  have hTne : T.Nonempty := ⟨l₀, hl₀, hBl₀⟩
  have hTbdd : BddBelow T := ⟨0, fun l hl => hl.1⟩
  set ls := sInf T with hls
  have hlsT : ls ∈ T := hTc.csInf_mem hTne hTbdd
  have hmin : ∀ l, 0 ≤ l → Γ l ≤ B → ls ≤ l := fun l h1 h2 => csInf_le hTbdd ⟨h1, h2⟩
  refine ⟨ls, hlsT.1, hlsT.2, hmin, ?_⟩
  rcases eq_or_lt_of_le (show (0:ℝ) ≤ ls from hlsT.1) with h0 | hpos
  · exact Or.inl h0.symm
  right
  -- below ls the budget is violated
  have hbelow : ∀ l, 0 ≤ l → l < ls → B < Γ l := by
    intro l h1 h2
    by_contra h
    push Not at h
    exact absurd (hmin l h1 h) (not_le.mpr h2)
  -- at ls the budget is tight
  have htight : Γ ls = B := by
    apply le_antisymm hlsT.2
    have hcl : IsClosed (Set.Ici 0 ∩ Γ ⁻¹' Set.Ici B) :=
      hGc.preimage_isClosed_of_isClosed isClosed_Ici isClosed_Ici
    have hsub : Set.Ico 0 ls ⊆ Set.Ici 0 ∩ Γ ⁻¹' Set.Ici B :=
      fun l hl => ⟨hl.1, (hbelow l hl.1 hl.2).le⟩
    have := closure_minimal hsub hcl
    rw [closure_Ico hpos.ne] at this
    exact (this ⟨hlsT.1, le_rfl⟩).2
  -- locate the piece
  classical
  set J := Finset.univ.filter (fun j : Fin (n + 1) => t j < ls) with hJ
  have hJne : J.Nonempty := ⟨0, by simp [hJ, ht0, hpos]⟩
  set j := J.max' hJne with hj
  have hjJ : t j < ls := by
    have := J.max'_mem hJne
    simp only [hJ, Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact this
  have hjmax : ∀ i, t i < ls → i ≤ j := fun i hi =>
    J.le_max' i (by simp [hJ, hi])
  have hj0 : 0 ≤ t j := by
    rw [← ht0]; exact htm.monotone (Fin.zero_le j)
  have hBa : B < Γ (t j) := hbelow (t j) hj0 hjJ
  by_cases hjl : j = Fin.last n
  · -- tail
    right
    obtain ⟨c, d, hcd⟩ := MPR.G1_affine N g0 xf _ htl
    have ea := hcd (t (Fin.last n)) (Set.mem_Ici.mpr le_rfl)
    have eb := hcd (t (Fin.last n) + 1) (Set.mem_Ici.mpr (by linarith))
    have el := hcd ls (Set.mem_Ici.mpr (by rw [← hjl]; exact hjJ.le))
    rw [← hjl] at ea eb ⊢
    refine ⟨hjJ, hBa, ?_⟩
    have hΓls : N.G1 g0 (xf ls) = B := htight
    have hBa' : B < N.G1 g0 (xf (t j)) := hBa
    rw [ea, eb]
    rw [el] at hΓls
    rw [ea] at hBa'
    have hd : d ≠ 0 := by
      intro hd; rw [hd] at hΓls hBa'; linarith
    have hden : c + t j * d - (c + (t j + 1) * d) = -d := by ring
    rw [hden]
    field_simp
    linear_combination hΓls
  · -- interior piece
    left
    have hjlt : j.val < n := by
      have := j.isLt
      have : j.val ≠ n := fun h => hjl (Fin.ext (by simp [h]))
      omega
    set k : Fin n := ⟨j.val, hjlt⟩ with hk
    have hkc : k.castSucc = j := Fin.ext rfl
    have hb : ls ≤ t k.succ := by
      by_contra h
      push Not at h
      have := hjmax k.succ h
      rw [Fin.le_def] at this
      simp [hk] at this
    obtain ⟨c, d, hcd⟩ := MPR.G1_affine N g0 xf _ (hpc k)
    rw [hkc] at hcd
    have hab : t j < t k.succ := lt_of_lt_of_le hjJ hb
    have ea := hcd (t j) ⟨le_rfl, hab.le⟩
    have eb := hcd (t k.succ) ⟨hab.le, le_rfl⟩
    have el := hcd ls ⟨hjJ.le, hb⟩
    have hΓb : Γ (t k.succ) ≤ B := htight ▸ anti ls (t k.succ) hb
    refine ⟨k, ?_⟩
    rw [hkc]
    refine ⟨hjJ, hb, hBa, hΓb, ?_⟩
    have hΓls : N.G1 g0 (xf ls) = B := htight
    have hBa' : B < N.G1 g0 (xf (t j)) := hBa
    rw [ea, eb]
    rw [el] at hΓls
    rw [ea] at hBa'
    have hd : d ≠ 0 := by
      intro hd; rw [hd] at hΓls hBa'; linarith
    have hden : c + t j * d - (c + t k.succ * d) = -((t k.succ - t j) * d) := by ring
    have hne : t k.succ - t j ≠ 0 := by linarith
    rw [hden]
    field_simp
    linear_combination hΓls
