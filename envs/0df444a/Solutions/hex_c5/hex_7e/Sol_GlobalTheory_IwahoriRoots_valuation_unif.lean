-- Prove2me | solution 1 for GlobalTheory.IwahoriRoots.valuation_unif
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:20:44.550608+00:00
-- url     : https://prove2.me/submissions/b6133c52-f120-4550-8bd8-813d10e28e51

import Definitions.hex_20.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnitLemmaGroup
import Definitions.hex_83.hex_86.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IwahoriEigenvaluesOfNewton
import Definitions.hex_3a.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsUnitDiagOfLower

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.UnitLemma Polynomial
noncomputable section
open GlobalTheory GlobalTheory.IwahoriRoots
open IsDedekindDomain
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {E : Type} [Field E]
  [Algebra O E] [IsFractionRing O E]
namespace GlobalTheory.IwahoriRoots
theorem _root_.solution (ϖ : O) (hϖ : Irreducible ϖ) :
    (IsDiscreteValuationRing.maximalIdeal O).valuation E (algebraMap O E ϖ) = WithZero.exp (-1 : ℤ) := by
  rw [HeightOneSpectrum.valuation_of_algebraMap]
  exact HeightOneSpectrum.intValuation_singleton _ hϖ.ne_zero
    ((IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).1 hϖ)
end GlobalTheory.IwahoriRoots
