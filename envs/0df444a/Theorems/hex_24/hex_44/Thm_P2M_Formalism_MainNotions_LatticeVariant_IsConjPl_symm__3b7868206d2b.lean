-- Prove2me | Theorems.hex_24.hex_44.Thm_P2M_Formalism_MainNotions_LatticeVariant_IsConjPl_symm__3b7868206d2b
-- name    : P2M_Formalism_MainNotions_LatticeVariant_IsConjPl_symm__3b7868206d2b
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T23:32:33.600625+00:00
-- url     : https://prove2.me/theorems/24443424-5bc8-5bcf-a534-2a4b8d5177dd
-- title:
--   P2 M Formalism Main Notions Lattice Variant Is Conj Pl symm  3b7868206d2b: P2 M Formalism Main Notions Lattice Variant Is Conj Pl symm  3b7868206d2b
-- statement:
--   The P2 M Formalism Main Notions Lattice Variant Is Conj Pl symm  3b7868206d2b construction uses the P2 M Formalism Main Notions Lattice Variant Is Conj Pl symm  3b7868206d2b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LinearIndependentSmulOfNeZero.lean#L389-L392
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LinearIndependentSmulOfNeZero.lean#L389-L392

import Mathlib
import Definitions.hex_09.hex_51.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeVariant
import Definitions.hex_65.hex_9b.Def_Formalism_SharpRestriction_LevelLetterCocycles_CurveIdealTorusProperties
import Definitions.hex_22.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_CommutingEndomorphismPreservesInvariants
import Definitions.hex_9f.hex_2d.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWReuse
import Definitions.hex_38.hex_16.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWHeckeDetFactors
import Definitions.hex_c8.hex_33.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CayleySignature
import Definitions.hex_49.hex_c0.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CommonEigenvectorBis
import Definitions.hex_1a.hex_02.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_NormLeOneOfMonicRoot
import Definitions.hex_8c.hex_86.Def_Formalism_SharpRestriction_LevelLetterCocycles_LinearIndependentSmulOfNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LatticeVariant
open Formalism.IrreducibleCountingLemmas.TW
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions
open Formalism.MainNotions.IntegralHeckeForms (HkIdx hkO)
open scoped TensorProduct
variable {D : Formalism.BasicNotions.D7}

theorem P2M_Formalism_MainNotions_LatticeVariant_IsConjPl_symm__3b7868206d2b {P P' : PlE D.host} (h : IsConjPl D.host P P') : IsConjPl D.host P' P := by sorry

alias «Formalism».«MainNotions».«LatticeVariant».«IsConjPl».«symm'» := P2M_Formalism_MainNotions_LatticeVariant_IsConjPl_symm__3b7868206d2b
