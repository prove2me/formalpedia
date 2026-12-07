-- Prove2me | Theorems.hex_0c.hex_5d.Thm_GlobalTheory_FinPl_CMAdele_eq_zero_of_infinite_and_finite_components_zero
-- name    : GlobalTheory.FinPl.CMAdele_eq_zero_of_infinite_and_finite_components_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-07T21:08:17.141606+00:00
-- url     : https://prove2.me/theorems/0c5ddc92-17cb-5dbb-8405-1d19c118638c
-- title:
--   Fin Pl: CMAdele eq zero of infinite and finite components zero
-- statement:
--   The Fin Pl construction uses the CMAdele eq zero of infinite and finite components zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/PlaceIdempotentActsOnSupportedAndOff.lean#L21-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/PlaceIdempotentActsOnSupportedAndOff.lean#L21-L48

import Mathlib
import Definitions.hex_e7.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsSumFrame
import Definitions.hex_70.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PlaceIdempotentActsOnSupportedAndOff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl GlobalTheory.MixPer GlobalTheory.MixModel ValuativeRel
open scoped Pointwise TensorProduct
open IsDedekindDomain NumberField
noncomputable section
open GlobalTheory GlobalTheory.FinPl

theorem GlobalTheory.FinPl.CMAdele_eq_zero_of_infinite_and_finite_components_zero (D : D7) (a : AE D) (h0 : infPart D a = 0) (hw : ∀ w : Pl D, compAt D w a = 0) :
    a = 0 := by sorry
