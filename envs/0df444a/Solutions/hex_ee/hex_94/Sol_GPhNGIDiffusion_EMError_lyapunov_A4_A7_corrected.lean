-- Prove2me | solution 1 for GPhNGIDiffusion.EMError.lyapunov_A4_A7_corrected
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T06:29:50.115187+00:00
-- url     : https://prove2.me/submissions/d26968b7-8102-440c-8fb3-332d1dc3a121
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_94.hex_f8.Def_EthierKurtz_SDEState
import Definitions.hex_0a.hex_d4.Def_GPhNGIDiffusion_EMError_Model
import Definitions.hex_9c.hex_cb.Def_GPhNGIDiffusion_EMError_Diffusion
import Definitions.hex_08.hex_b5.Def_GPhNGIDiffusion_EMError_Lyapunov
import Theorems.hex_62.hex_6d.Thm_GPhNGIDiffusion_EMError_dieker_gao_cqlf
import Theorems.hex_3d.hex_aa.Thm_GPhNGIDiffusion_EMError_lyapunovA4_of_cqlf

open Matrix
open GPhNGIDiffusion.EMError

theorem solution {d : ℕ} (M : Model d) :
    ∃ (Q : Matrix (Fin d) (Fin d) ℝ) (κ c2 c₁ c₁' : ℝ),
      Q.PosDef ∧ (∑ i, ∑ j, |Q i j|) = 1 ∧
      (Q * M.R + M.Rᵀ * Q).PosDef ∧
      (Q * ((1 - Matrix.of (fun i (_ : Fin d) => M.p i)) * M.R)
        + (M.Rᵀ * (1 - Matrix.of (fun (_ : Fin d) j => M.p j))) * Q).PosSemidef ∧
      0 < κ ∧ 0 < c2 ∧
      IsLyapunovFn M (lyapunovA4 M Q κ c2) c₁ c₁' := by
  obtain ⟨Q, hQ, h1, h2⟩ := dieker_gao_cqlf M
  -- `d ≥ 1` since `∑ pᵢ = 1`
  have hd : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · subst h; have := M.hp_sum; simp at this
    · exact h
  set s : ℝ := ∑ i, ∑ j, |Q i j| with hs_def
  have hs : 0 < s := by
    have h00 : 0 < Q ⟨0, hd⟩ ⟨0, hd⟩ := hQ.diag_pos
    have hle : |Q ⟨0, hd⟩ ⟨0, hd⟩| ≤ s := by
      calc |Q ⟨0, hd⟩ ⟨0, hd⟩| ≤ ∑ j, |Q ⟨0, hd⟩ j| :=
            Finset.single_le_sum (f := fun j => |Q ⟨0, hd⟩ j|) (fun _ _ => abs_nonneg _)
              (Finset.mem_univ _)
        _ ≤ s := Finset.single_le_sum (f := fun i => ∑ j, |Q i j|)
              (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ _)
    exact lt_of_lt_of_le (abs_pos.2 h00.ne') hle
  have hsi : 0 < s⁻¹ := inv_pos.2 hs
  set Q' := s⁻¹ • Q with hQ'
  have hQ'1 : (Q' * M.R + M.Rᵀ * Q') = s⁻¹ • (Q * M.R + M.Rᵀ * Q) := by
    simp [hQ', smul_add]
  have hQ'2 : (Q' * ((1 - Matrix.of (fun i (_ : Fin d) => M.p i)) * M.R)
        + (M.Rᵀ * (1 - Matrix.of (fun (_ : Fin d) j => M.p j))) * Q') =
      s⁻¹ • (Q * ((1 - Matrix.of (fun i (_ : Fin d) => M.p i)) * M.R)
        + (M.Rᵀ * (1 - Matrix.of (fun (_ : Fin d) j => M.p j))) * Q) := by
    simp [hQ', smul_add]
  obtain ⟨κ, c2, c₁, c₁', hκ, hc2, hV⟩ := lyapunovA4_of_cqlf M Q' (hQ.smul hsi)
    (hQ'1 ▸ h1.smul hsi) (hQ'2 ▸ h2.smul hsi.le)
  refine ⟨Q', κ, c2, c₁, c₁', hQ.smul hsi, ?_, hQ'1 ▸ h1.smul hsi, hQ'2 ▸ h2.smul hsi.le,
    hκ, hc2, hV⟩
  simp only [hQ', Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hsi]
  have : ∑ x, ∑ x_1, s⁻¹ * |Q x x_1| = s⁻¹ * s := by
    rw [hs_def, Finset.mul_sum]; congr 1; funext i; rw [Finset.mul_sum]
  rw [this, inv_mul_cancel₀ hs.ne']
