-- Prove2me | solution 1 for UnitaryProducts.PaperProof.norm_centeredSymmetrize
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:21:07.104034+00:00
-- url     : https://prove2.me/submissions/09dcb358-f3fd-4699-af5a-9df8748636f5

module
public import Definitions.hex_16.hex_a8.Def_UnitaryProducts_Walks_LogarithmDerivative
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Definitions.hex_83.hex_25.Def_UnitaryProducts_PaperProof_CenteredDuhamel
public import Theorems.hex_3f.hex_2a.Thm_UnitaryProducts_evol_mem_unitary


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex Real Set Filter MeasureTheory Matrix
open scoped Topology Matrix.Norms.L2Operator
open UnitaryProducts UnitaryProducts.Corrector
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution {Θ : 𝕄} (hΘ : Θ.IsHermitian) (V : 𝕄) :
    ‖centeredSymmetrize Θ V‖ = ‖V‖ := by
  rw [centeredSymmetrize, norm_smul, Complex.norm_I, one_mul,
    CStarRing.norm_mul_mem_unitary _ (evol_mem_unitary hΘ _),
    CStarRing.norm_mem_unitary_mul _ (evol_mem_unitary hΘ _)]
end UnitaryProducts.PaperProof
