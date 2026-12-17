-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.MixZ.DivCyc.length_quot_of_isLocalization
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T14:13:09.69715+00:00
-- url     : https://prove2.me/submissions/cd714733-9430-4cc0-9bc9-0efa96ce0ca2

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
import Theorems.hex_d4.hex_7e.Thm_GlobalTheory_CompanionTheory_MixZ_DivCyc_length_quot_ringEquiv
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_5d.hex_11.Thm_GlobalTheory_OrderNorm_length_quot_ringEquiv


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
namespace GlobalTheory.CompanionTheory.MixZ.DivCyc
theorem _root_.solution {O S : Type*} [CommRing O] [CommRing S] [Algebra O S] (p : Ideal O) [p.IsPrime]
    [IsLocalization.AtPrime S p] (g : O) :
    Module.length S (S ⧸ Ideal.span {algebraMap O S g}) =
      Module.length (Localization.AtPrime p) (Localization.AtPrime p ⧸ Ideal.span {algebraMap O (Localization.AtPrime p) g}) := by
  let e : Localization.AtPrime p ≃ₐ[O] S := IsLocalization.algEquiv p.primeCompl _ _
  rw [length_quot_ringEquiv e.toRingEquiv]
  have : e.toRingEquiv (algebraMap O _ g) = algebraMap O S g := e.commutes g
  rw [this]
end GlobalTheory.CompanionTheory.MixZ.DivCyc
