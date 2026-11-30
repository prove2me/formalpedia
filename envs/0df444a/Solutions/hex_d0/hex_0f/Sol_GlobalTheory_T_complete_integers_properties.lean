-- Prove2me | solution 1 for GlobalTheory.T.complete_integers_properties
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:28:17.999852+00:00
-- url     : https://prove2.me/submissions/295f7fda-ff42-4b6d-b870-66158f308e17

import Mathlib
import Definitions.hex_e3.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_CompleteIntegersProperties
import Definitions.hex_ad.hex_a8.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_IsPolLatticePlane
import Definitions.hex_9c.hex_55.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_CompleteIntegersPropertiesStatement
import Theorems.hex_ed.hex_21.Thm_GlobalTheory_CompanionTheory_Ar_HT_padicComplete_integers_structure


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct NumberField GlobalTheory GlobalTheory.PDivGroup GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.HT ReciprocityTheory.ChartRestriction.G.Semi
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (O : Type) [CommRing O] [IsDomain O] [Algebra O C] (hv : v.Integers O) (hp : v (p : C) < 1) (hO : IsAdicComplete (Ideal.span {(p : O)}) O), Nonempty (Algebra ℤ_[p] O) ∧ HenselianLocalRing O ∧ IsIntegrallyClosed O ∧ ValuationRing O ∧ IsAlgClosed (FractionRing O) ∧ IsFractionRing O C := by
  first | exact @GlobalTheory.CompanionTheory.Ar.HT.padicComplete_integers_structure | exact GlobalTheory.CompanionTheory.Ar.HT.padicComplete_integers_structure | (intros; apply GlobalTheory.CompanionTheory.Ar.HT.padicComplete_integers_structure <;> assumption)
end _root_.GlobalTheory.T
