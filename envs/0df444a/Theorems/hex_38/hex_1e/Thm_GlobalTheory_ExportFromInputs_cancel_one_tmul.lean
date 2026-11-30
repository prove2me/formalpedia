-- Prove2me | Theorems.hex_38.hex_1e.Thm_GlobalTheory_ExportFromInputs_cancel_one_tmul
-- name    : GlobalTheory.ExportFromInputs.cancel_one_tmul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T23:11:05.445376+00:00
-- url     : https://prove2.me/theorems/381e9910-bf0e-58f8-a6a3-283baae6b417
-- title:
--   Export From Inputs: cancel one tmul
-- statement:
--   The Export From Inputs construction uses the cancel one tmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsLatInOfIndexLe.lean#L95-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsLatInOfIndexLe.lean#L95-L101

import Mathlib
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_8b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LengthCommensurableOfIsLatIn
import Definitions.hex_07.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LenRBaseChangeSubquotient
import Definitions.hex_e5.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthCommensurableSpanSpanOfDetNeZero
import Definitions.hex_c2.hex_95.Def_Development_AbelianVarietyTheory_Counterexamples_NonGaloisSurvey_MemTypeSubspaceIffUnipotentCharacter
import Definitions.hex_9a.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsLatInOfIndexLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction.Gen Formalism.MainNotions.IntegralHeckeForms
open scoped TensorProduct
open GlobalTheory GlobalTheory.ExportFromInputs
variable {O R S W : Type} [CommRing O] [CommRing R] [CommRing S] [Algebra O R] [Algebra R S] [Algebra O S]
  [IsScalarTower O R S] [AddCommGroup W] [Module O W]

theorem GlobalTheory.ExportFromInputs.cancel_one_tmul (x : R ⊗[O] W) :
    TensorProduct.AlgebraTensorModule.cancelBaseChange O R S S W ((1 : S) ⊗ₜ[R] x) =
      LinearMap.rTensor W (IsScalarTower.toAlgHom O R S).toLinearMap x := by sorry
