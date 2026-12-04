-- Prove2me | solution 1 for GlobalTheory.Proof.ModelAtPrimeToLevel.ModelAtAll.core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T21:48:55.343152+00:00
-- url     : https://prove2.me/submissions/92b55256-a07d-4683-9e97-da2a60a24661

import Mathlib
import Definitions.hex_92.hex_fb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_UnifAt
import Definitions.hex_1f.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_LawsProved
import Definitions.hex_42.hex_21.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_PremisesOfProper
import Definitions.hex_07.hex_03.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsAlgebraMapEqOfValVLeOne
import Definitions.hex_28.hex_57.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_UniformizationClosedSplit
import Definitions.hex_3e.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ModelAtBare
import Theorems.hex_dd.hex_98.Thm_GlobalTheory_Proof_ModelAtPrimeToLevel_modelAtBare_of_modelAtSt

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
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.ModelAtPrimeToLevel
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.IndefiniteRowSideFullHecke.UniformizationClosedSplit
open scoped CategoryTheory.Obj
namespace GlobalTheory.Proof.ModelAtPrimeToLevel
namespace ModelAtAll
theorem _root_.solution (h : ModelAtAll) : ModelAtCore :=
  fun D T hT j hj la _ => modelAtBare_of_modelAtSt (h D T hT j hj la)
end ModelAtAll
end GlobalTheory.Proof.ModelAtPrimeToLevel
