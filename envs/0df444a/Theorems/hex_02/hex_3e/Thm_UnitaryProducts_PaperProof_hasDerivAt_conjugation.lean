-- Prove2me | Theorems.hex_02.hex_3e.Thm_UnitaryProducts_PaperProof_hasDerivAt_conjugation
-- name    : UnitaryProducts.PaperProof.hasDerivAt_conjugation
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:28:17.44451+00:00
-- url     : https://prove2.me/theorems/023ef7ad-d0d0-53da-a997-89aafc266dcd
-- title:
--   Paper Proof: has Deriv At conjugation
-- statement:
--   Product rule for exponential conjugation; `evol Ω (-t)` is `exp(i t Ω)`.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/FactAdjoint.lean#L33-L51
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/FactAdjoint.lean#L33-L51

module
public import Definitions.hex_73.hex_7e.Def_UnitaryProducts_Prose_UnitStepsCorrector
public import Definitions.hex_28.hex_7e.Def_UnitaryProducts_Prose_UnitStepsWalks
public import Definitions.hex_9b.hex_4a.Def_UnitaryProducts_PaperProof_FactAdjoint
set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator
open Real Complex Set UnitaryProducts.Corrector
open UnitaryProducts.Paper UnitaryProducts.Paper.UnitStepsProse UnitaryProducts.Prose
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.PaperProof.hasDerivAt_conjugation (Ω : 𝕄) {Y : ℝ → 𝕄} {Y' : 𝕄} {t : ℝ}
    (hY : HasDerivAt Y Y' t) :
    HasDerivAt (fun s ↦ evol Ω (-s) * Y s * evol Ω s)
      (evol Ω (-t) * (Y' + I • adL Ω (Y t)) * evol Ω t) t := by sorry
