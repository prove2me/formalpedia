-- Prove2me | Theorems.hex_15.hex_49.Thm_GlobalTheory_T_point_data_nonempty
-- name    : GlobalTheory.T.point_data_nonempty
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-09T19:35:23.409198+00:00
-- url     : https://prove2.me/theorems/15490ff9-850a-5947-9da3-51807326075c
-- title:
--   T: point data nonempty
-- statement:
--   The T construction uses the point data nonempty property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PointDataNonemptyStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PointDataNonemptyStatement.lean#L6-L7

import Mathlib
import Definitions.hex_d5.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PointDataNonempty
import Definitions.hex_e8.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MultiplicationLatticeSecond
import Definitions.hex_f4.hex_81.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PointDataNonemptyStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts GlobalTheory.ShFam GlobalTheory.LocM
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.point_data_nonempty : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (Xo : ∀ l : Level H, Moduli Dw l) (p : ℕ) (W : ValuationSubring ℂ), p.Prime → (p : ℂ) ∈ W.nonunits → ∀ (Y : LocalSystem Xo p W) (i₀ : Idx H p), (∀ i, (Y i).SplitFibres ∧ (Y i).N3) → ∀ (i : Idx H p) (C : Formalism.MainNotions.DIV.Cons.SCF p) (P : PointsOfFlagModel.PtC (Y i) C), Nonempty (DatAt (Y i) P) := by sorry
