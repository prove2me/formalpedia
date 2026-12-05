-- Prove2me | Theorems.hex_2c.hex_5f.Thm_P2M_ChowFormHeightComparison__CF_V_le_ker_constantCoeff_a51601bb10d8
-- name    : P2M_ChowFormHeightComparison__CF_V_le_ker_constantCoeff_a51601bb10d8
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T22:54:51.007622+00:00
-- url     : https://prove2.me/theorems/2c5fb344-51d2-54ec-9c63-79a2a9a03363
-- title:
--   P2 M Chow Form Height Comparison  CF V le ker constant Coeff a51601bb10d8: P2 M Chow Form Height Comparison  CF V le ker constant Coeff a51601bb10d8
-- statement:
--   The P2 M Chow Form Height Comparison  CF V le ker constant Coeff a51601bb10d8 construction uses the P2 M Chow Form Height Comparison  CF V le ker constant Coeff a51601bb10d8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/FinrankEqOfDimZero.lean#L76-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/FinrankEqOfDimZero.lean#L76-L83

import Definitions.hex_fb.hex_4f.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_GenIdeal
import Definitions.hex_ed.hex_db.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ProjPointIdealMemProjComponentsOfIsProjPureDim
import Definitions.hex_3c.hex_cf.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_FinrankEqOfDimZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section
open CategoryTheory AlgebraicGeometry NumberField MvPolynomial IsDedekindDomain TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory GlobalTheory.CechPic GlobalTheory.Cartier
open GroundTheory.Heights₂.Heights (IsProjPrime IsHomogIdeal IsRelevant relComps localMult chowDegree reduceMod divCycle)
open ChowFormHeightComparison₂ ChowFormHeightComparison₂.CF ChowFormHeightComparison₂.CF.V
variable {κ Ω : Type} [Field κ] [Field Ω] [Algebra κ Ω] {m : ℕ}

theorem P2M_ChowFormHeightComparison__CF_V_le_ker_constantCoeff_a51601bb10d8 {P : Ideal (MvPolynomial (Fin m) κ)} (h : IsProjPrime P) :
    P ≤ RingHom.ker (constantCoeff : MvPolynomial (Fin m) κ →+* κ) := by sorry

alias «ChowFormHeightComparison₂».«CF».«V».«le_ker_constantCoeff» := P2M_ChowFormHeightComparison__CF_V_le_ker_constantCoeff_a51601bb10d8
