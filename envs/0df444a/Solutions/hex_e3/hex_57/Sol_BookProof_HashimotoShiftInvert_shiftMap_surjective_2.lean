-- Prove2me | solution 2 for BookProof.HashimotoShiftInvert.shiftMap_surjective
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-03T03:38:01.800333+00:00
-- url     : https://prove2.me/submissions/f8986be8-db1e-4fc7-b4b0-b9d7411a1631

-- Generated from ChapterHashimotoShiftInvert.lean — solution of BookProof.HashimotoShiftInvert.shiftMap_surjective
import Mathlib
import Definitions.hex_5f.hex_40.Def_ChapterHashimotoShiftInvert
import Theorems.hex_4d.hex_00.Thm_BookProof_HashimotoShiftInvert_shiftRange_isClosed
import Theorems.hex_71.hex_20.Thm_BookProof_HashimotoShiftInvert_shiftRange_orthogonal_eq_bot
open BookProof.HashimotoShiftInvert




open BookProof.FarisLavine BookProof.YangMillsFriedrichs BookProof.YangMillsFriedrichsLimit
open BookProof.HermiteGalerkin
open Filter Topology

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] {Dom : Submodule ℂ F}
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {Dom : Submodule ℂ F}

set_option maxHeartbeats 1000000 in
theorem solution {A : Dom →ₗ[ℂ] F} (hsym : SymmetricOn Dom A)
    (hpos : ∀ x : Dom, 0 ≤ quadForm A x)
    (hsa : ∀ w u : F, (∀ v : Dom, (inner ℂ (A v) w : ℂ) = inner ℂ (v : F) u) →
      ∃ h : w ∈ Dom, A ⟨w, h⟩ = u)
    {γ : ℝ} (hγ : 0 < γ) : Function.Surjective (shiftMap A γ) := by

  have hclosed : IsClosed ((shiftRange A γ : Submodule ℂ F) : Set F) :=
    shiftRange_isClosed hsym hpos hsa hγ
  haveI : CompleteSpace (shiftRange A γ) := hclosed.completeSpace_coe
  have htop : shiftRange A γ = ⊤ := by
    have h1 := Submodule.orthogonal_orthogonal (shiftRange A γ)
    rw [shiftRange_orthogonal_eq_bot hpos hsa hγ, Submodule.bot_orthogonal_eq_top] at h1
    exact h1.symm
  intro u
  have hmem : u ∈ shiftRange A γ := by rw [htop]; trivial
  exact hmem
