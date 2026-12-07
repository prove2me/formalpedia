-- Prove2me | solution 1 for GlobalTheory.T.rational_datum_small_field_form_hecke_scalar_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:27:34.461796+00:00
-- url     : https://prove2.me/submissions/deb9ac6b-609e-45b6-925e-2909006a40b3

import Mathlib
import Definitions.hex_f0.hex_72.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RationalDatumSmallFieldFormHeckeScalarUnit
import Definitions.hex_38.hex_00.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnivChar
import Definitions.hex_a9.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RationalDatumSmallFieldFormHeckeScalarUnitStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_b7.hex_9e.Thm_GlobalTheory_TwUnit_isKsForm_and_unit


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links IsDedekindDomain NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.ExportSeries GlobalTheory.SeriesTie GlobalTheory.TwInputs GlobalTheory.TwSys GlobalTheory.TwAll GlobalTheory.SupLaw GlobalTheory.LiftLeaf
open Formalism.MainNotions.IntegralHeckeForms (TwOK ClsQ HkIdx V0 Fm0 FullRk SgJ BasisOf)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (X : RealSide D) (E : IntegralHeckeForms.XD D) (Y : SerSide X E), (∀ j, 1 ≤ j → j ≤ D.R.m → (Y.S.A j).IsKsForm) ∧ ∀ i b P, P ∉ D.ntw.S0 i → ∃ u : (D.ntw.O i)ˣ, Y.H.cHk i b 1 P = algebraMap (D.ntw.O i) (FractionRing (D.ntw.O i)) u := by
  first | exact @GlobalTheory.TwUnit.isKsForm_and_unit | exact GlobalTheory.TwUnit.isKsForm_and_unit | (intros; apply GlobalTheory.TwUnit.isKsForm_and_unit <;> assumption)
end _root_.GlobalTheory.T
