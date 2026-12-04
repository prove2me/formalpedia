-- Prove2me | solution 1 for GlobalTheory.VacuumFockLaws.cart_mul_onb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T10:31:31.70231+00:00
-- url     : https://prove2.me/submissions/43f27478-e536-41f8-b5f9-100f86f1ad3c

import Mathlib
import Definitions.hex_34.hex_0a.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_VacuumFockVectors
import Definitions.hex_97.hex_d5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_HermitianSymplecticScalars
import Definitions.hex_0b.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaSquareIntegrable
import Definitions.hex_44.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PureTensorOInjective
import Definitions.hex_c8.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_VacuumFockOfThetaSquareIntegrable
import Theorems.hex_8a.hex_43.Thm_GlobalTheory_VacuumFockLaws_Jm_eq
import Theorems.hex_a0.hex_f7.Thm_GlobalTheory_FockCompare_Rel_cart


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix Complex
open GlobalTheory.Chain GlobalTheory.IndefiniteRowSideFullHecke.VacuumFockVectors GlobalTheory.IndefiniteRowSideFullHecke.HermitianSymplecticScalars
open GlobalTheory.Ker (ipO)
open scoped Classical ComplexConjugate
open GlobalTheory GlobalTheory.VacuumFockLaws
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V W : HSp D} {S S' : D.what₂.Tau → SPar}
namespace GlobalTheory.VacuumFockLaws
theorem _root_.solution (M : DSModel V S) (τ : D.what₂.Tau) :
    cart M τ * onb M τ = onb M τ * diagonal fun a => (sgnAt M τ a : ℂ) := by
  have hu : IsUnit (M.fr τ).det := (Matrix.isUnit_iff_isUnit_det _).mp (M.fr_unit τ)
  unfold cart onb
  rw [← Jm_eq, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]
end GlobalTheory.VacuumFockLaws
