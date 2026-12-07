-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RankinSelbergTorusIntegrals.mp_Rr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:17:45.034831+00:00
-- url     : https://prove2.me/submissions/26371436-e636-41d8-860f-7ad0da31484d

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_af.hex_07.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergThirdOfSecondFourth
import Theorems.hex_20.hex_87.Thm_GroundTheory_Automorphic_Spherical_DomLE_refl
import Theorems.hex_3d.hex_41.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_refl
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology
open GroundTheory.LocalField GroundTheory.Automorphic
open Ad3 Ad3.R
open scoped ValuativeRel ENNReal ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinSelbergTorusIntegrals
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
namespace GlobalTheory.CompanionTheory.RankinSelbergTorusIntegrals
theorem _root_.solution (ψ : AddChar F Circle) : MeasurePreserving (Rr (F := F))
    ((selfDualMeasure ψ).prod ((selfDualMeasure ψ).prod ((selfDualMeasure ψ).prod (selfDualMeasure ψ))))
    ((m2 ψ).prod (m2 ψ)) := by
  set d := selfDualMeasure ψ
  have hid : MeasurePreserving (MeasurableEquiv.refl F) d d := MeasurePreserving.id d
  have h1 := hid.prod ((measurePreserving_prodAssoc d d d).symm MeasurableEquiv.prodAssoc)
  have h2 := hid.prod ((Measure.measurePreserving_swap (μ := d) (ν := d)).prod hid)
  have h3 := hid.prod (measurePreserving_prodAssoc d d d)
  have h4 := (measurePreserving_prodAssoc d d (d.prod d)).symm MeasurableEquiv.prodAssoc
  have hE : MeasurePreserving (MeasurableEquiv.finTwoArrow (α := F)).symm (d.prod d) (m2 ψ) :=
    (measurePreserving_finTwoArrow d).symm _
  have h5 := hE.prod hE
  exact h5.comp (h4.comp (h3.comp (h2.comp h1)))
end GlobalTheory.CompanionTheory.RankinSelbergTorusIntegrals
