-- Prove2me | solution 1 for AutobidInapprox.thm45_instance_gap
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T02:55:13.719739+00:00
-- url     : https://prove2.me/submissions/57c611a7-aa66-4ca3-83c3-2db18e021a9b

import Mathlib
import Definitions.hex_6f.hex_f3.Def_AutobidInapprox_CspInstance
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence
import Theorems.hex_c1.hex_cf.Thm_AutobidInapprox_thm45_soundness
import Theorems.hex_0c.hex_74.Thm_AutobidInapprox_thm45_completeness

noncomputable section
open Classical
open AutobidInapprox

theorem solution (d : ℕ) (L ι : Type) [Fintype L] [Fintype ι] (hd : 1 ≤ d)
    (hs : 2 ≤ Fintype.card L) (hC : 1 ≤ Fintype.card ι) (cl : ι → Finset (Fin d × L))
    (δ ε : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hε : 0 < ε) (hε2 : ε < 1 / 2)
    (M lam K η β : ℝ) (hM : M = 2 / δ) (hlam : lam = 2 * d / δ)
    (hK : K = lam * M * (Fintype.card L - 1) / ε)
    (hη : η = δ * Fintype.card ι / (d * (Fintype.card L * M + K))) (hβ : β = η * M) :
    (∀ (z : Fin d → L) (T : ℕ), 1 ≤ T →
      ∃ (m : ℕ → (Fin d × L) ⊕ ι → ℝ) (x : ℕ → (Fin d × L) ⊕ ι → (Fin d × Option L) ⊕ ι → ℝ),
        (cspInstance d L ι cl η M K ε).IsSecondPriceSeq T β m x ∧
        ((Finset.univ.filter (fun c => ∃ p ∈ cl c, z p.1 = p.2)).card : ℝ) ≤
          (cspInstance d L ι cl η M K ε).seqRevenue T m x) ∧
    ∀ (T : ℕ) (m : ℕ → (Fin d × L) ⊕ ι → ℝ)
      (x : ℕ → (Fin d × L) ⊕ ι → (Fin d × Option L) ⊕ ι → ℝ),
      (cspInstance d L ι cl η M K ε).IsSecondPriceSeq T β m x →
      ∃ z : Fin d → L, (cspInstance d L ι cl η M K ε).seqRevenue T m x ≤
        4 * δ * Fintype.card ι +
          ((Finset.univ.filter (fun c => ∃ p ∈ cl c, z p.1 = p.2)).card : ℝ) := by
  set s : ℝ := (Fintype.card L : ℝ) with hsdef
  set nC : ℝ := (Fintype.card ι : ℝ) with hnCdef
  have hs2 : (2 : ℝ) ≤ s := by rw [hsdef]; exact_mod_cast hs
  have hnC : (1 : ℝ) ≤ nC := by rw [hnCdef]; exact_mod_cast hC
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hMge : 2 ≤ M := by rw [hM, le_div_iff₀ hδ]; linarith
  have hM1 : 1 ≤ M := by linarith
  have hMpos : 0 < M := by linarith
  have hlampos : 0 < lam := by rw [hlam]; positivity
  have hlam1 : 1 < lam := by
    rw [hlam, lt_div_iff₀ hδ]; linarith
  have hKpos : 0 < K := by
    rw [hK]; apply div_pos _ hε; apply mul_pos (mul_pos hlampos hMpos); linarith
  have hden : 0 < (d : ℝ) * (s * M + K) := by positivity
  have hηpos : 0 < η := by rw [hη]; positivity
  have hθ : lam * M * s / K < 1 := by
    rw [div_lt_one hKpos, hK, lt_div_iff₀ hε]
    have h1 : 0 < s - 1 - s * ε := by nlinarith
    nlinarith [mul_pos (mul_pos hlampos hMpos) h1]
  refine ⟨fun z T hT => ?_, fun T m x hseq => ?_⟩
  · obtain ⟨m, x, h1, _, _, h2⟩ := thm45_completeness d L ι cl η M K ε β hηpos.le hKpos.le hM1
      hε.le (by rw [hβ]; positivity) z T hT
    exact ⟨m, x, h1, h2⟩
  · haveI : Nonempty L := Fintype.card_pos_iff.1 (by omega)
    obtain ⟨z, hz⟩ := thm45_soundness d L ι cl η M K ε β lam hηpos hKpos hM1 hε hlam1 hθ
      (le_of_eq hβ) T m x hseq
    refine ⟨z, le_trans hz ?_⟩
    -- the four error terms are each at most δ|C|
    have e1 : η * (d * (s * M + K)) = δ * nC := by
      rw [hη]; field_simp
    have e2 : (d : ℝ) * s * β ≤ δ * nC := by
      rw [hβ, ← e1]
      have : (d : ℝ) * s * (η * M) = η * (d * (s * M)) := by ring
      rw [this]
      apply mul_le_mul_of_nonneg_left _ hηpos.le
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith
    have e3 : 2 * (d : ℝ) * nC / lam = δ * nC := by
      rw [hlam]; field_simp
    have e4 : 2 * nC / M = δ * nC := by
      rw [hM]; field_simp
    rw [← hsdef, ← hnCdef]
    linarith
