-- Prove2me | Theorems.hex_18.hex_3a.Thm_GlobalTheory_T_inRealCone_cell_of_linearPiece_through_cellPoint
-- name    : GlobalTheory.T.inRealCone_cell_of_linearPiece_through_cellPoint
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T04:54:46.622028+00:00
-- url     : https://prove2.me/theorems/183a1c0b-162d-592c-9752-0aa7701a03c1
-- title:
--   T: in Real Cone cell of linear Piece through cell Point
-- statement:
--   The T construction uses the in Real Cone cell of linear Piece through cell Point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/InRealConeCellOfLinearPieceThroughCellPointStatement.lean#L6-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/InRealConeCellOfLinearPieceThroughCellPointStatement.lean#L6-L11

import Mathlib
import Definitions.hex_c4.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InRealConeCellOfLinearPieceThroughCellPoint
import Definitions.hex_3e.hex_20.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfIsOrbFormConst
import Definitions.hex_c9.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InRealConeCellOfLinearPieceThroughCellPointStatement
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.inRealCone_cell_of_linearPiece_through_cellPoint : ∀ {O : Type} [CommRing O] (bar : O → O) (φ : InvFun O) {X : Type} [AddCommGroup X] [Module O X] [Module.Finite O X] {m k : ℕ}
  (γ : Fin m → LinearMap.BilinForm ℤ X) (γ' : Fin k → LinearMap.BilinForm ℤ X), IsCell bar φ γ → (∀ i, γ' i ∈ balForms bar X) →
  (∀ i y, 0 ≤ γ' i y y) → φ.LinearOn γ' →
  ∀ (β : LinearMap.BilinForm ℤ X) (a : Fin m → ℝ) (b : Fin k → ℝ), (∀ j, 0 ≤ a j) → (∀ i, 0 < b i) →
    toReal β = ∑ j, a j • toReal (γ j) → toReal β = ∑ i, b i • toReal (γ' i) → ∀ i, InRCone γ (γ' i) := by sorry
