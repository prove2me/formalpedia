-- Prove2me | solution 1 for UnitaryProducts.hasGap_of_exact_distance
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:25:21.825538+00:00
-- url     : https://prove2.me/submissions/b5c8e85d-77fd-45e1-9822-56e56e17f8a5

module
public import Definitions.hex_65.hex_f8.Def_UnitaryProducts_Comparison_EndpointGap
public import Definitions.hex_86.hex_92.Def_UnitaryProducts_Spectral_ExactGap
public import Theorems.hex_8a.hex_bb.Thm_UnitaryProducts_finiteSpectralDistance_eq_margin

set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator
open Finset
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts
theorem _root_.solution {A : 𝕄} (hA : A.IsHermitian) {m r : ℝ}
    (S : Finset (Fin d)) (hS : S.Nonempty) (hR : Sᶜ.Nonempty)
    (hmem : ∀ i, i ∈ S ↔ |hA.eigenvalues i - m| ≤ r)
    (hleft : ∃ i ∈ S, hA.eigenvalues i = m - r)
    (hright : ∃ i ∈ S, hA.eigenvalues i = m + r) :
    HasGap hA m r (finiteSpectralDistance hA.eigenvalues hA.eigenvalues S Sᶜ hS hR) := by
  have heq := finiteSpectralDistance_eq_margin hA.eigenvalues hA.eigenvalues S Sᶜ hS hR
    (fun i hi ↦ (hmem i).mp hi) hleft hright (fun j hj ↦
      (lt_of_not_ge (fun h ↦ (Finset.mem_compl.mp hj) ((hmem j).mpr h))).le)
  intro i
  by_cases hi : i ∈ S
  · exact Or.inl ((hmem i).mp hi)
  · right
    have hb := Finset.inf'_le (fun j ↦ |hA.eigenvalues j-m|-r) (Finset.mem_compl.mpr hi)
    rw [heq]
    linarith
end UnitaryProducts
