-- Prove2me | solution 1 for GlobalTheory.T.eq_cyclotomicCharacter_of_isCyc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T04:42:38.953376+00:00
-- url     : https://prove2.me/submissions/26d8da76-035a-482a-8ba8-af143b282491

import Mathlib
import Definitions.hex_37.hex_92.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CycEqImage
import Mathlib
import Definitions.hex_ed.hex_ca.Def_ReciprocityTheory_ReductiveGroups_TraceFormulas_LatDefs
import Definitions.hex_1e.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_H2EquivOfTorsionCharacter
import Definitions.hex_e6.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousTwoCocycleMultipleOfFundamental
import Definitions.hex_09.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicCoboundaryOfDivisible
import Definitions.hex_30.hex_86.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FactorMemCocyclesPowQuot
import Definitions.hex_0a.hex_78.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CycEqImageStatement
import Theorems.hex_ca.hex_48.Thm_GlobalTheory_CycImage_cyc_eq_image


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.Gal Formalism.RepresentationBoundsCohomology.LOC ReciprocityTheory.ChartRestriction.T2 GlobalTheory.LocDualInt
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ_[p] (PadicAlgCl p)} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [TopologicalSpace O] {G : Type} [Group G] [TopologicalSpace G], PadicCoeff p O → ∀ (φ : ℤ_[p] →+* O) (i : G ≃ₜ* GK p K) {ε : G →* Oˣ}, IsCyc p K (carry i ε) → ∀ g : G, ((ε g : Oˣ) : O) = φ ((cyclotomicCharacter (PadicAlgCl p) p (MulSemiringAction.toRingAut (GK p K) (PadicAlgCl p) (i g)) : ℤ_[p]ˣ) : ℤ_[p]) := by
  first | exact @GlobalTheory.CycImage.cyc_eq_image | exact GlobalTheory.CycImage.cyc_eq_image | (intros; apply GlobalTheory.CycImage.cyc_eq_image <;> assumption)
end _root_.GlobalTheory.T
