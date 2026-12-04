-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.ParabolicLeviDecomposition.measurable_subgroupOfEquivOfLe_symm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:17:17.977612+00:00
-- url     : https://prove2.me/submissions/ca61a6a1-e09e-404a-a91a-71931d21ee24

import Mathlib
import Definitions.hex_ab.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAuxiliaryPlaceNotMemFinset
import Definitions.hex_b6.hex_0a.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ParabolicLeviDecomposition

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain GlobalTheory.SmGL GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary GlobalTheory.SplitWeil Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped NNReal
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.ParabolicLeviDecomposition
variable (F : Type) [Field F] [NumberField F] (r : ℕ) (S : Finset (HeightOneSpectrum (𝓞 F)))
variable {F r S} (P : ∀ v : S, ParabLevi (Fv F v.1) r)
variable {H : Type} [Group H] [MeasurableSpace H] {T M : Subgroup H}
namespace GlobalTheory.IndefiniteRowSideFullHecke.ParabolicLeviDecomposition
theorem _root_.solution (h : T ≤ M) : Measurable (Subgroup.subgroupOfEquivOfLe h).symm :=
  (measurable_subtype_coe.subtype_mk (h := fun t => h t.2)).subtype_mk
end GlobalTheory.IndefiniteRowSideFullHecke.ParabolicLeviDecomposition
