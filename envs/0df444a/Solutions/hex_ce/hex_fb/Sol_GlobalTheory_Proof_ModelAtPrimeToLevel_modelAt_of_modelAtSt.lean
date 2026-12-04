-- Prove2me | solution 1 for GlobalTheory.Proof.ModelAtPrimeToLevel.modelAt_of_modelAtSt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T12:04:37.278605+00:00
-- url     : https://prove2.me/submissions/8820bb1b-e906-4b01-8ea2-68c5790c76b4

import Mathlib
import Definitions.hex_92.hex_fb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_UnifAt
import Definitions.hex_1f.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_LawsProved
import Definitions.hex_42.hex_21.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_PremisesOfProper
import Definitions.hex_07.hex_03.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsAlgebraMapEqOfValVLeOne
import Definitions.hex_28.hex_57.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_UniformizationClosedSplit
import Definitions.hex_3e.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ModelAtBare
import Theorems.hex_dd.hex_98.Thm_GlobalTheory_Proof_ModelAtPrimeToLevel_modelAtBare_of_modelAtSt
import Theorems.hex_9b.hex_9d.Thm_GlobalTheory_Proof_ModelAtPrimeToLevel_modelAt_iff_uniform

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
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
namespace GlobalTheory.Proof.ModelAtPrimeToLevel
theorem _root_.solution {Xo : Moduli Dw l} {c : Coeff l}
    (h : ∀ la : HeightOneSpectrum (𝓞 c.F), PrimeToLevel c la → ModelAtSt Xo c la) : ModelAt Xo c :=
  (modelAt_iff_uniform Xo c).2 fun la hla => modelAtBare_of_modelAtSt (h la hla)
end GlobalTheory.Proof.ModelAtPrimeToLevel
