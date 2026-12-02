-- Prove2me | solution 1 for UnitaryProducts.proj_univ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:15:25.067248+00:00
-- url     : https://prove2.me/submissions/b1e7a198-0c38-4b9c-a6d3-39965e4e1754

module
public import Definitions.hex_41.hex_95.Def_UnitaryProducts_Corrector_ExponentialAverage
public import Definitions.hex_73.hex_71.Def_UnitaryProducts_Evolution_Simulation
public import Definitions.hex_43.hex_71.Def_UnitaryProducts_Spectral_SinTheta
public import Definitions.hex_72.hex_7e.Def_UnitaryProducts_Corrector_Commutator
public import Theorems.hex_da.hex_0e.Thm_UnitaryProducts_ext_basis
public import Theorems.hex_13.hex_b5.Thm_UnitaryProducts_inner_proj


set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator
open NormedSpace Complex Set UnitaryProducts.Corrector
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts
theorem _root_.solution (b : OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d))) (ev : Fin d → ℝ)
    (x : EuclideanSpace ℂ (Fin d)) : proj b ev Set.univ x = x :=
  ext_basis b fun j ↦ by rw [inner_proj]; simp
end UnitaryProducts
