-- Prove2me | solution 1 for GlobalTheory.Proof.ModelAtPrimeToLevel.modelAt_of_modelAtAll
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T12:42:04.602098+00:00
-- url     : https://prove2.me/submissions/0912fc22-6734-413d-b17b-f229db02035d

import Mathlib
import Definitions.hex_92.hex_fb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_UnifAt
import Definitions.hex_1f.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_LawsProved
import Definitions.hex_42.hex_21.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_PremisesOfProper
import Definitions.hex_07.hex_03.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsAlgebraMapEqOfValVLeOne
import Definitions.hex_28.hex_57.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_UniformizationClosedSplit
import Definitions.hex_3e.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ModelAtBare
import Theorems.hex_c4.hex_2c.Thm_GlobalTheory_Proof_ModelAtPrimeToLevel_ModelAtAll_core
import Theorems.hex_aa.hex_29.Thm_GlobalTheory_Proof_ModelAtPrimeToLevel_modelAtCore_iff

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
theorem _root_.solution (h : ModelAtAll) :
    ∀ (D : D7) (T : Top D), LawsP T → ∀ j : ℕ, InR D j → ModelAt (T.Q.Xo j) T.Q.c :=
  modelAtCore_iff.1 h.core
end GlobalTheory.Proof.ModelAtPrimeToLevel
