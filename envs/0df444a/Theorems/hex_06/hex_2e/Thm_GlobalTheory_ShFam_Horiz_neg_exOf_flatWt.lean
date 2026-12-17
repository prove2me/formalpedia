-- Prove2me | Theorems.hex_06.hex_2e.Thm_GlobalTheory_ShFam_Horiz_neg_exOf_flatWt
-- name    : GlobalTheory.ShFam.Horiz.neg_exOf_flatWt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T03:06:16.157649+00:00
-- url     : https://prove2.me/theorems/062e4a93-0bd0-5067-ab36-f086594b0433
-- title:
--   Horiz: neg ex Of flat Wt
-- statement:
--   The Horiz construction uses the neg ex Of flat Wt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FlatSectionEqHorizontalGenerator.lean#L116-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FlatSectionEqHorizontalGenerator.lean#L116-L138

import Mathlib
import Definitions.hex_3f.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PtFJQOver
import Definitions.hex_e9.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlatSectionIsFlat
import Definitions.hex_72.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_H0NeBotOfHorizontalFunction
import Definitions.hex_f8.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEquivComp
import Definitions.hex_59.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoordinateSectionsOfWeightStatement
import Definitions.hex_3f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLocalEquationFlagPointsStatement
import Definitions.hex_76.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HolomorphicOnProjectiveConstStatement
import Definitions.hex_84.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PeriodRelabelMatrixStatement
import Definitions.hex_cf.hex_67.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PeriodUnfoldedFamilyPointStatement
import Definitions.hex_db.hex_38.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagTorusAlgebraicallyClosedStatement
import Definitions.hex_e6.hex_a5.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_OrthonormalBaseFrameNeg
import Definitions.hex_8f.hex_f2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_UnitHmE
import Definitions.hex_b3.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlatSectionEqHorizontalGenerator
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Hor
open ReciprocityTheory.ChartRestriction.G.FD
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.Horiz
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}

theorem GlobalTheory.ShFam.Horiz.neg_exOf_flatWt (τ : GlobalTheory.AllWt.Psi H) (z : Letter Dw) :
    -GlobalTheory.AllWt.exOf Dw (GlobalTheory.FlatLine.flatWt Dw τ) 0 (some z) = expo Dw (detSym Dw (fun _ => false) none τ.1) z := by sorry
