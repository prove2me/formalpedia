-- Prove2me | Theorems.hex_20.hex_ea.Thm_Formalism_MainNotions_LatticeVariant_sIdx_add_real
-- name    : Formalism.MainNotions.LatticeVariant.sIdx_add_real
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T20:23:00.976033+00:00
-- url     : https://prove2.me/theorems/20ea67cd-f8b4-57c7-b901-c443ec9463f1
-- title:
--   Lattice Variant: s Idx add real
-- statement:
--   The Lattice Variant construction uses the s Idx add real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LinearIndependentSmulOfNeZero.lean#L809-L815
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LinearIndependentSmulOfNeZero.lean#L809-L815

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
open scoped TensorProduct
open Formalism.IrreducibleCountingLemmas.TW (relLen)
open Formalism.MainNotions.IntegralHeckeForms (IsLatIn)
open Formalism.MainNotions.BlochKatoReduction.Gen (nval)
variable {R W : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [AddCommGroup W] [Module R W]

theorem Formalism.MainNotions.LatticeVariant.sIdx_add_real (l : ℕ) {M N P V : Submodule R W} (hM : IsLatIn M V) (hN : IsLatIn N V)
    (hP : IsLatIn P V) :
    Formalism.MainNotions.IntegralHeckeForms.sIdx l M N + Formalism.MainNotions.IntegralHeckeForms.sIdx l N P = Formalism.MainNotions.IntegralHeckeForms.sIdx l M P := by sorry
