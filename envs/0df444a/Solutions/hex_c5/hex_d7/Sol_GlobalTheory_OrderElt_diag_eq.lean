-- Prove2me | solution 1 for GlobalTheory.OrderElt.diag_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T09:50:42.141489+00:00
-- url     : https://prove2.me/submissions/05988b76-776f-40f8-bf04-cede91413d49

import Mathlib
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlowPolSt
import Definitions.hex_36.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLevelFormAlongDvrStatement
import Definitions.hex_5c.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationTransferWithFunction
import Definitions.hex_5b.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdealAlongDvrArcs
import Definitions.hex_16.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_PsiCoordExistsUniqueUpToUnitLocal
import Definitions.hex_bf.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SymmetricFormSumOfSquaresStatement
import Definitions.hex_b1.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BoundaryFormInLocalConeStatement
import Definitions.hex_85.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalBoundaryIdealGenerated
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef
open GlobalTheory GlobalTheory.OrderElt
namespace GlobalTheory.OrderElt
theorem _root_.solution {R : Type} [CommRing R] [IsDomain R] {Dg : DegPre R} {W : Type} [CommRing W] {f : R →+* W} {ϖ : W}
    {be : LinearMap.BilinForm ℤ Dg.X} (hF : FormAt Dg f ϖ be) (y : Dg.X) :
    be y y = 2 * ((be y y / 2).toNat : ℤ) := by
  obtain ⟨r', n, -, hn, -⟩ := hF y
  rw [hn]; omega
end GlobalTheory.OrderElt
