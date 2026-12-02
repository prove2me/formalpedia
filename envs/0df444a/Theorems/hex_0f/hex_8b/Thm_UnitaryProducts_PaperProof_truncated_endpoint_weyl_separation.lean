-- Prove2me | Theorems.hex_0f.hex_8b.Thm_UnitaryProducts_PaperProof_truncated_endpoint_weyl_separation
-- name    : UnitaryProducts.PaperProof.truncated_endpoint_weyl_separation
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:51:40.181152+00:00
-- url     : https://prove2.me/theorems/0f8b7772-99b5-5086-b79f-be8c0bc41ecd
-- title:
--   Paper Proof: truncated endpoint weyl separation
-- statement:
--   Remark 3.8: every eigenvalue outside the band is separated from its entire
--   hull by `Γ`; Weyl leaves the other perturbed eigenvalues at distance at least
--   `Γ-ε > ε`, while precisely the original indices lie in the `ε` collar.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/RemTruncatedEndpoints.lean#L93-L136
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/RemTruncatedEndpoints.lean#L93-L136

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_71.hex_d8.Def_UnitaryProducts_PaperProof_PropTransfer
public import Definitions.hex_1a.hex_06.Def_UnitaryProducts_PaperProof_ThmTransfer
public import Definitions.hex_7f.hex_f7.Def_UnitaryProducts_PaperProof_ExTruncationBits
public import Definitions.hex_3e.hex_ba.Def_UnitaryProducts_PaperProof_RemTruncatedEndpoints
set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator InnerProductSpace BigOperators
open Set UnitaryProducts.Paper
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.PaperProof.truncated_endpoint_weyl_separation {A D : 𝕄}
    (hA : A.IsHermitian) (hD : D.IsHermitian) {S : Finset (Fin d)}
    (hS : IsBand hA S) (he : ‖A - D‖ < bandGap hA hS / 2) :
    let a := S.inf' hS.1 hA.eigenvalues
    let b := S.sup' hS.1 hA.eigenvalues
    let ε := ‖A - D‖
    let Γ := bandGap hA hS
    (∀ i, i ∈ S ↔ hD.eigenvalues i ∈ Icc (a - ε) (b + ε)) ∧
    (∀ i, i ∉ S → ∀ x ∈ Icc a b, Γ ≤ |hA.eigenvalues i - x| ∧
      Γ - ε ≤ |hD.eigenvalues i - x|) ∧ ε < Γ - ε := by sorry
