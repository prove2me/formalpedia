-- Prove2me | Theorems.hex_27.hex_65.Thm_GlobalTheory_TwSys_InertiaElt_isUnit_sub_one
-- name    : GlobalTheory.TwSys.InertiaElt.isUnit_sub_one
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T22:27:57.088952+00:00
-- url     : https://prove2.me/theorems/276516b5-7cc9-5963-9c6d-4f84a411321a
-- title:
--   Inertia Elt: is Unit sub one
-- statement:
--   The Inertia Elt construction uses the is Unit sub one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsTameInertiaElementAtAuxiliaryPrime.lean#L52-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsTameInertiaElementAtAuxiliaryPrime.lean#L52-L62

import Mathlib
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_f5.hex_23.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTameInertiaElementAtAuxiliaryPrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys
open scoped TensorProduct
open GlobalTheory GlobalTheory.TwSys GlobalTheory.TwSys.InertiaElt
open Filter Topology

theorem GlobalTheory.TwSys.InertiaElt.isUnit_sub_one {O : Type*} [CommRing O] [IsDomain O] {n : ℕ} {ζ : O} (hn : IsUnit (n : O))
    (h : IsPrimitiveRoot ζ n) (h1 : 1 < n) : IsUnit (ζ - 1) := by sorry
