-- Prove2me | Theorems.hex_39.hex_7c.Thm_GlobalTheory_FlagCell2_CellDens_dens_cellForm
-- name    : GlobalTheory.FlagCell2.CellDens.dens_cellForm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T12:03:48.662257+00:00
-- url     : https://prove2.me/theorems/397c671b-ac38-522d-b199-b69f1f17b505
-- title:
--   Cell Dens: dens cell Form
-- statement:
--   The Cell Dens construction uses the dens cell Form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TopDegreeDensityBaseFormTimesFibreClass.lean#L69-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TopDegreeDensityBaseFormTimesFibreClass.lean#L69-L95

import Mathlib
import Definitions.hex_58.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BsLApply
import Definitions.hex_61.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopDegreeDensityBaseFormMulFibreVolumeStatement
import Definitions.hex_17.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DzWedgeDzbarSumPowCardEqFactorialDetProdStatement
import Definitions.hex_b9.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopDegreeDensityBlockTriangularDiagonalBlocksStatement
import Definitions.hex_57.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DdcLeviFormEqZeroOfComplexLineInvariantStatement
import Definitions.hex_97.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradedSquaredLengthUpperUnitriangularGramEqOfAgrStatement
import Definitions.hex_c1.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradedLinePotentialHessianDetOwnRowStatement
import Definitions.hex_a2.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdFubiniStudyDensitiesEqFlagCellInvariantDensiStatement
import Definitions.hex_4e.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffAtFlagCellGradedLinePotentialStatement
import Definitions.hex_d8.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopDegreeDensityBaseFormTimesFibreClass
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_2e.hex_d4.Thm_ReciprocityTheory_L2DbarEstimates_F_dens

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MvPolynomial MeasureTheory Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.FlagBundle GlobalTheory.HermFrame GlobalTheory.GoodMetric GlobalTheory.CxForm GlobalTheory.LineForm GlobalTheory.ChernCalc GlobalTheory.FlagCell2
open GlobalTheory.FlagFibre (Low)
open scoped Matrix ContDiff ComplexOrder ENNReal Classical
open GlobalTheory GlobalTheory.FlagCell2 GlobalTheory.FlagCell2.CellDens

theorem GlobalTheory.FlagCell2.CellDens.dens_cellForm : ∀ (ι : Type) [Fintype ι] (m : ι → ℕ) (n d : ℕ) (ε : Fin n ≃ Fin d ⊕ Cell m) (G : V d → Mat m ℂ) (a : V d → Alt d) (w : V n), (∀ τ, (G (bsL ε w) τ).PosDef) → (∀ τ, MContDiffAt 2 (fun v => G v τ) (bsL ε w)) → dens (cellForm ε G a w) = dens (a (bsL ε w)) * (fibDens (G (bsL ε w)) (fb ε w) : ℝ) := by sorry
