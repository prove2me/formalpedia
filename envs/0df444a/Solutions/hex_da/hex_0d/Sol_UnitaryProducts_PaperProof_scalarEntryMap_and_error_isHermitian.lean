-- Prove2me | solution 1 for UnitaryProducts.PaperProof.scalarEntryMap_and_error_isHermitian
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:07:09.280171+00:00
-- url     : https://prove2.me/submissions/b396fd1b-f212-43d9-85f9-f24e5f598601

module
public import Definitions.hex_3a.hex_f6.Def_UnitaryProducts_Prose_ChainSteps
public import Definitions.hex_77.hex_5e.Def_UnitaryProducts_Prose_FineSteps
public import Definitions.hex_7f.hex_f7.Def_UnitaryProducts_PaperProof_ExTruncationBits
public import Theorems.hex_7d.hex_06.Thm_UnitaryProducts_PaperProof_scalarEntryMap_adjoint

set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator
open Set UnitaryProducts.Paper
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution (F : ℝ → ℝ) (hodd : Function.Odd F)
    {A : 𝕄} (hA : A.IsHermitian) :
    (scalarEntryMap F A).IsHermitian ∧ (A - scalarEntryMap F A).IsHermitian := by
  have hm : (scalarEntryMap F A).IsHermitian := by
    change (scalarEntryMap F A).conjTranspose = scalarEntryMap F A
    rw [scalarEntryMap_adjoint F hodd A, hA.eq]
  exact ⟨hm, hA.sub hm⟩
end UnitaryProducts.PaperProof
