-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Fan.StarSubdivision.isTwG_starFun
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T14:24:18.438636+00:00
-- url     : https://prove2.me/submissions/ff2149c0-5b56-4e22-8b28-7984b41512b0

import Mathlib
import Definitions.hex_b3.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsStarSubdivisionInvariantPolyhedralFan
import Definitions.hex_9c.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsBaryStageStart
import Definitions.hex_9b.hex_15.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_VoronoiMeans_VorFunEvalEqFineMean
import Definitions.hex_31.hex_eb.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_StarDepthTwistedGaloisStatement
import Definitions.hex_b0.hex_c7.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_StrictStarFunctionBoundsStatement
import Definitions.hex_29.hex_ee.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_StarFunctionLinearOnCellStatement
import Definitions.hex_b1.hex_5b.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_IsStarOfClausesStatement
import Definitions.hex_5f.hex_a9.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_StarIntegralValuesPolyhedralStatement
import Definitions.hex_00.hex_7b.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_ExistsStarSubdivision

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.PolCell GlobalTheory.CompanionTheory.Ar.Fan
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fan GlobalTheory.CompanionTheory.Ar.Fan.StarSubdivision
namespace GlobalTheory.CompanionTheory.Ar.Fan.StarSubdivision
theorem _root_.solution {O : Type} [CommRing O] [Module.Finite ℤ O] {bar : O → O} {w0 : O} {ψ w : InvFun O}
    (hψ : IsTwG w0 ψ) (hd : IsTwG w0 (starDepth bar ψ w)) (K D : ℕ) :
    IsTwG w0 (starFun bar ψ w K D) := fun σ hσ n B => by
  show _ * (_ * _ + _) = _ * (_ * _ + _)
  rw [hψ σ hσ n B, hd σ hσ n B]
end GlobalTheory.CompanionTheory.Ar.Fan.StarSubdivision
