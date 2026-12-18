-- Prove2me | solution 1 for ProperEqExtensive.PPADRed.circuit
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T08:27:31.000134+00:00
-- url     : https://prove2.me/submissions/fe181479-0acd-4695-9cfe-c66a073b8842

import Theorems.hex_62.hex_62.Thm_ProperEqExtensive_PPADRed_circ_math
import Theorems.hex_e4.hex_f5.Thm_ProperEqExtensive_PPADRed_circ_poly

open ProperEqExtensive ProperEqExtensive.PPADRed

theorem solution :
    ∃ P : List Bool → List Bool, CookPvsNP.PolyTimeComputable P ∧
      ∀ Γ : EFG, Γ.IsPolymatrix → ∃ (C : Circuit) (N : ℕ), P Γ.enc = encNat N ++ encCircuit C ∧
        C.HasShape N N ∧ C.IsPL ∧ C.MapsCube N N ∧
        ∀ z : Fin N → ℝ, z ∈ cube N → C.toFun N z = z →
          Γ.IsEpsSeqProperEqFloor (ppadEps Γ) (Γ.unflat (Circuit.extend z)) := by
  obtain ⟨P, hP, hspec⟩ := circ_poly
  exact ⟨P, hP, fun Γ hΓ => ⟨gen Γ, 1 + Γ.dim, hspec Γ, circ_math Γ hΓ⟩⟩
