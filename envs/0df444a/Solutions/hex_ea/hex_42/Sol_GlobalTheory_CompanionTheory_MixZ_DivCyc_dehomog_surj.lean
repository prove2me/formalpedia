-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.MixZ.DivCyc.dehomog_surj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T14:13:05.314598+00:00
-- url     : https://prove2.me/submissions/4d2487b9-6a5f-4e52-81e0-c765dd11fd01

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
import Theorems.hex_de.hex_04.Thm_GlobalTheory_CompanionTheory_MixZ_DivCyc_dehomog_X
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_dd.hex_2a.Thm_GlobalTheory_CompanionTheory_MPDict_Spec_closure_mratio
import Theorems.hex_1d.hex_5e.Thm_GlobalTheory_SS_OrdProd_InSpan_closure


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
open GroundTheory.Heights₂.Heights (coordDeg localQuotLength)
open GlobalTheory.CompanionTheory.MPDict.Spec (mratio Phi)
namespace GlobalTheory.CompanionTheory.MixZ.DivCyc
theorem _root_.solution (c : ∀ k, Bk n k) : Function.Surjective (dehomog c) := by
  intro v
  have hle : Subring.closure (Set.range (mratio c)) ≤ (dehomog c).range := by
    rw [Subring.closure_le]
    rintro _ ⟨q, rfl⟩
    exact ⟨X q, dehomog_X c q⟩
  exact hle ((GlobalTheory.CompanionTheory.MPDict.Spec.closure_mratio c) ▸ Subring.mem_top v)
end GlobalTheory.CompanionTheory.MixZ.DivCyc
