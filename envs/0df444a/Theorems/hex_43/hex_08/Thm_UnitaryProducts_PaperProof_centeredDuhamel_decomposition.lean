-- Prove2me | Theorems.hex_43.hex_08.Thm_UnitaryProducts_PaperProof_centeredDuhamel_decomposition
-- name    : UnitaryProducts.PaperProof.centeredDuhamel_decomposition
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:21:01.872723+00:00
-- url     : https://prove2.me/theorems/430899a7-c189-59af-9a89-981d54afca5b
-- title:
--   Paper Proof: centered Duhamel decomposition
-- statement:
--   Lemma A.3: the two integrals for `X` and `Λ`, together with the
--   last verification line `[Ω, Λ] = Ω' - X`.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/CenteredDuhamel.lean#L191-L205
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/CenteredDuhamel.lean#L191-L205

module
public import Definitions.hex_16.hex_a8.Def_UnitaryProducts_Walks_LogarithmDerivative
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Definitions.hex_83.hex_25.Def_UnitaryProducts_PaperProof_CenteredDuhamel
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

theorem UnitaryProducts.PaperProof.centeredDuhamel_decomposition (Ω D : 𝕄) :
    centeredDuhamel Ω D =
      (∫ τ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), evol Ω (-τ) * D * evol Ω τ) ∧
    centeredRemainder Ω D =
      -I • (∫ τ in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
        ∫ σ in (0 : ℝ)..τ, evol Ω (-σ) * D * evol Ω σ) ∧
    adL Ω (centeredRemainder Ω D) = D - centeredDuhamel Ω D := by sorry
