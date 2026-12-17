-- Prove2me | Theorems.hex_11.hex_97.Thm_GlobalTheory_T_integral_adapted_triangular_bounded
-- name    : GlobalTheory.T.integral_adapted_triangular_bounded
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T14:19:32.966496+00:00
-- url     : https://prove2.me/theorems/119701e3-f576-57c5-b41c-a14574ebf1ee
-- title:
--   T: integral adapted triangular bounded
-- statement:
--   The T construction uses the integral adapted triangular bounded property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatrixRegularAdaptedLocalStatement.lean#L14-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatrixRegularAdaptedLocalStatement.lean#L14-L17

import Mathlib
import Definitions.hex_e6.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixRegularAdaptedLocal
import Definitions.hex_69.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockUniOne
import Definitions.hex_20.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixRegularAdaptedLocalStatement
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField CategoryTheory AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula Formalism.L2.Pj GlobalTheory GlobalTheory.ArInt GlobalTheory.VB GlobalTheory.CovTest GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Toroidal GlobalTheory.ArLieBase
open GlobalTheory.TwoLat GlobalTheory.OrthFilt GlobalTheory.VdmRec GlobalTheory.TrueGeo
open GlobalTheory.LieVB (omega)
open GlobalTheory.LocM (tanEv)
open Formalism.MainNotions.DIV.Cons (intO)
open scoped Classical
open GlobalTheory.LieFilt
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.integral_adapted_triangular_bounded : ∀ {K : Type} [NormedField K] [IsUltrametricDist K] {κ : Type} [Fintype κ] (bl : κ → ℕ) {g : ℕ}
    (P : Matrix (Fin g) κ K) (w : κ ≃ Fin g), IntAdapted bl P → (∀ k : ℕ, ‖minor bl w k P‖ = 1) →
    ∀ Q : Matrix κ κ K, BlockUni bl Q → (∀ z z', bl z < bl z' → (P * Q) (w z) z' = 0) → ∀ b z, ‖(P * Q) b z‖ ≤ 1 := by sorry
