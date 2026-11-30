-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.RootHt.FinLocal.place_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:06:30.326274+00:00
-- url     : https://prove2.me/submissions/fd8abf6a-8f70-4338-b521-f98484c1e187

import Mathlib
import Definitions.hex_f4.hex_39.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocRatio
import Definitions.hex_78.hex_44.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GrGenOfIsFlagVBOn
import Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway
import Definitions.hex_78.hex_98.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GradedSandwichDegreeBoundStatement
import Definitions.hex_8f.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegularFunctionalSpecializesStatement
import Definitions.hex_75.hex_da.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelLocalizationAtPrimeStatement
import Definitions.hex_2c.hex_59.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordValuationBoundLocalStatement
import Definitions.hex_5d.hex_77.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordDegreeBoundCharZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open GlobalTheory.CompanionTheory.Ar.RootHt GroundTheory.Heights₂.Heights
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.RootHt GlobalTheory.CompanionTheory.Ar.RootHt.FinLocal
namespace GlobalTheory.CompanionTheory.Ar.RootHt.FinLocal
theorem _root_.solution (L : Type) [Field L] [NumberField L] (v : FinitePlace L) (d : 𝓞 L)
    (hd : d ∉ (FinitePlace.maximalIdeal v).asIdeal) : v (algebraMap (𝓞 L) L d) = 1 := by
  rw [← FinitePlace.norm_embedding_eq]
  exact (FinitePlace.norm_eq_one_iff_notMem L _ d).2 hd
end GlobalTheory.CompanionTheory.Ar.RootHt.FinLocal
