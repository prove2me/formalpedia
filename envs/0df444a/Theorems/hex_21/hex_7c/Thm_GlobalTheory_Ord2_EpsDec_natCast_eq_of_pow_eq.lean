-- Prove2me | Theorems.hex_21.hex_7c.Thm_GlobalTheory_Ord2_EpsDec_natCast_eq_of_pow_eq
-- name    : GlobalTheory.Ord2.EpsDec.natCast_eq_of_pow_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T11:03:27.19158+00:00
-- url     : https://prove2.me/theorems/217c0009-376c-5d6d-8c26-3cb0b8cabb93
-- title:
--   Eps Dec: nat Cast eq of pow eq
-- statement:
--   The Eps Dec construction uses the nat Cast eq of pow eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CyclotomicCharCongruentOneOnDecompositionGroup.lean#L9-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CyclotomicCharCongruentOneOnDecompositionGroup.lean#L9-L13

import Mathlib
import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_ce.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCharacterPrimeConductorDegreePrimePow
import Definitions.hex_6e.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CyclotomicCharCongruentOneOnDecompositionGroup
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
open scoped Matrix
open GlobalTheory GlobalTheory.Ord2 GlobalTheory.Ord2.EpsDec

theorem GlobalTheory.Ord2.EpsDec.natCast_eq_of_pow_eq {M : Type} [CommMonoid M] {ζ : M} {N : ℕ} (hζ : IsPrimitiveRoot ζ N) (hN : N ≠ 0)
    {a b : ℕ} (h : ζ ^ a = ζ ^ b) : (a : ZMod N) = b := by sorry
