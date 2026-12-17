-- Prove2me | Theorems.hex_30.hex_ac.Thm_GlobalTheory_CompanionTheory_MixZ_DivCyc_coheight_eq_one_iff
-- name    : GlobalTheory.CompanionTheory.MixZ.DivCyc.coheight_eq_one_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T12:45:56.911956+00:00
-- url     : https://prove2.me/theorems/30ac7798-992a-53f6-b385-3b399986bcd3
-- title:
--   Div Cyc: coheight eq one iff
-- statement:
--   The Div Cyc construction uses the coheight eq one iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CoordinateDivisorMultiplicitySum.lean#L309-L336
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CoordinateDivisorMultiplicitySum.lean#L309-L336

import Mathlib
import Definitions.hex_fa.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSmoothHermCombLine
import Definitions.hex_ff.hex_80.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_CoheightEqOneOfDimClosure
import Definitions.hex_db.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLineBundleSectionsGenerateIdealSheaf
import Definitions.hex_39.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedSubschemeModLProjective
import Definitions.hex_45.hex_19.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DimOfIsArithVar
import Definitions.hex_20.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PointIdealMultiprojectivePrime
import Definitions.hex_cc.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SpecializesIffPointIdealLe
import Definitions.hex_62.hex_27.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MultiprojectivePrimeEqPointIdeal
import Definitions.hex_c2.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DictExistsPtIdealEqBot
import Definitions.hex_aa.hex_78.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_POrbitChartMult
import Definitions.hex_ed.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoordinateDivisorMultiplicitySum
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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
open CategoryTheory AlgebraicGeometry Limits TopologicalSpace MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.ProjSpace GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.ArInt
open GroundTheory.Arith.SchemeCoh GroundTheory.Arith.SchemeCoh.ProjSpace
open ReciprocityTheory.ChartRestriction.G.Geo (MRing IsMultiHomog IsRelevant IsMultiProjPrime divSupp multAt geoNum charOf)
open GlobalTheory.CompanionTheory.MPDict GlobalTheory.CompanionTheory.MixZ GlobalTheory GlobalTheory.ProjBlowup
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MixZ GlobalTheory.CompanionTheory.MixZ.DivCyc
variable {m : ℕ} {n : Fin (m + 1) → ℕ}

theorem GlobalTheory.CompanionTheory.MixZ.DivCyc.coheight_eq_one_iff {α : Type*} [Preorder α] {g w : α} (hanti : ∀ a b : α, a ≤ b → b ≤ a → a = b)
    (hg : ∀ x, x ≤ g) :
    Order.coheight w = 1 ↔ w ≠ g ∧ ∀ v, w < v → v = g := by sorry
