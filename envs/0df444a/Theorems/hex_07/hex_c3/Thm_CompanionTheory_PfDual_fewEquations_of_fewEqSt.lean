-- Prove2me | Theorems.hex_07.hex_c3.Thm_CompanionTheory_PfDual_fewEquations_of_fewEqSt
-- name    : CompanionTheory.PfDual.fewEquations_of_fewEqSt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T18:05:14.164568+00:00
-- url     : https://prove2.me/theorems/07c37324-5915-5723-b269-058c416cb888
-- title:
--   Pf Dual: few Equations of few Eq St
-- statement:
--   The Pf Dual construction uses the few Equations of few Eq St property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/ProductFormulaTheory/DualAbelianSchemes/FewEqBridge.lean#L15-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/ProductFormulaTheory/DualAbelianSchemes/FewEqBridge.lean#L15-L20

import Mathlib
import Definitions.hex_e3.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OneFormMapEqKaehlerDifferentialMap
import Definitions.hex_97.hex_44.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_FewEquationsStatementStatement
import Definitions.hex_f9.hex_7f.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_DualAbelianSchemes_FewEqBridge
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF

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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual CompanionTheory.ObstructionTrivialLocus
open GlobalTheory.CechDR MainStatements.Hodge
attribute [local instance] Over.cartesianMonoidalCategory
open CompanionTheory CompanionTheory.PfDual

theorem CompanionTheory.PfDual.fewEquations_of_fewEqSt (hF : FewEqSt) (hLe : H1StructureDimLe) : FewEquations := by sorry
