-- Prove2me | solution 1 for ProperEqExtensive.T57.ppad_reduction
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:57:12.569707+00:00
-- url     : https://prove2.me/submissions/18575362-fe54-4c99-9881-84914bf3291c

import Theorems.hex_e0.hex_55.Thm_ProperEqExtensive_PPADRed_circuit
import Theorems.hex_a8.hex_45.Thm_ProperEqExtensive_PPADRed_extract
import Theorems.hex_35.hex_e0.Thm_ProperEqExtensive_PPADRed_code_inj

open ProperEqExtensive ProperEqExtensive.PPADRed

theorem solution : SearchReduces (exactPEProblem EFG.IsPolymatrix) ppadProblem := by
  obtain ⟨P, hP, hspec⟩ := circuit
  obtain ⟨P', hP', hext⟩ := extract
  refine ⟨P, P', hP, hP', fun c y hy => ?_⟩
  by_cases hc : ∃ Γ : EFG, Γ.IsPolymatrix ∧ c = Γ.enc
  · obtain ⟨Γ, hΓ, rfl⟩ := hc
    obtain ⟨C, N, hPc, hshape, hPL, hcube, hfix⟩ := hspec Γ hΓ
    rcases hy with hy | ⟨C', N', hshape', hPL', hcube', hc', z, rfl, hzc, hzfix⟩
    · exact absurd ⟨C, N, hshape, hPL, hcube, hPc⟩ hy
    · obtain ⟨rfl, rfl⟩ := code_inj N N' C C' (hPc.symm.trans hc')
      have hfl := hfix (fun k => (z k : ℝ)) hzc hzfix
      obtain ⟨x, hx1, hx2⟩ := hext Γ hΓ N z hfl
      exact Or.inr ⟨Γ, hΓ, rfl, x, hx1, hx2⟩
  · exact Or.inl hc
