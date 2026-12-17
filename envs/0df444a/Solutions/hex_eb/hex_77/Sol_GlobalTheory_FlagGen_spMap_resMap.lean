-- Prove2me | solution 1 for GlobalTheory.FlagGen.spMap_resMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T18:04:16.831275+00:00
-- url     : https://prove2.me/submissions/5e19fd23-e302-40d4-81a3-ca31cd96d093

import Mathlib
import Definitions.hex_34.hex_8a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdmissibleRepresentationFactorisation
import Definitions.hex_28.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpMapResMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FlagGen
namespace GlobalTheory.FlagGen
theorem _root_.solution {A : Type} [CommRing A] (x : Sp A) : spMap (resMap x) = (Sp A).fromSpecResidueField x :=
  Spec.map_preimage _
end GlobalTheory.FlagGen
