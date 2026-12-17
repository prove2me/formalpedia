-- Prove2me | solution 1 for GlobalTheory.ShFam.Pad.AdmTest.finiteTwisting_lineBundle
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:10:06.250717+00:00
-- url     : https://prove2.me/submissions/54e56c7a-8bef-4ac1-be6e-f95c47d03fcc

import Mathlib
import Definitions.hex_77.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LineModel
import Definitions.hex_30.hex_bb.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsFormOfEqRatioPowMul
import Definitions.hex_cb.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuationLtOneOfInvNotMem
import Definitions.hex_e3.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FiniteTwistingNotIsGenerator

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo GlobalTheory.LocM
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Pad.AdmTest
namespace GlobalTheory.ShFam.Pad.AdmTest
theorem _root_.solution (R : Type) [CommRing R] (N : ℕ) : (finiteCoverTwistingSheaf R N).lb = GlobalTheory.ProjSpace.O1 R N := rfl
end GlobalTheory.ShFam.Pad.AdmTest
