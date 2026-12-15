-- Prove2me | solution 1 for HighEntropyLimit.BD_le_WD
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-15T21:01:20.592108+00:00
-- url     : https://prove2.me/submissions/8a60eb72-e47d-4eff-a51f-06ca9de2fc07

import Mathlib
import Definitions.hex_12.hex_66.Def_HighEntropyLimit_Setup
open HighEntropyLimit
open Filter Topology
theorem solution (S : Setup) (ρ : S.DensityOp) :
    BD S ρ ≤ WD S (S.entropy ρ) := by
  obtain ⟨B, hB⟩ := S.D_bounded
  obtain ⟨σ0, hσ0⟩ := S.gaussian_exists
  have hBD : ∀ ρ' : S.DensityOp, BD S ρ' ≤ B := by
    intro ρ'
    unfold BD
    refine le_trans (csInf_le ⟨0, ?_⟩ ⟨σ0, hσ0, rfl⟩) (hB ρ' σ0)
    rintro d ⟨σ, -, rfl⟩
    exact S.D_nonneg ρ' σ
  unfold WD
  refine le_csSup ⟨B, ?_⟩ ⟨ρ, rfl, rfl⟩
  rintro b ⟨ρ', -, rfl⟩
  exact hBD ρ'

