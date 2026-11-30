-- Prove2me | Theorems.hex_34.hex_ec.Thm_Formalism_MainNotions_LatticeVariant_det_mxOf_lTensor
-- name    : Formalism.MainNotions.LatticeVariant.det_mxOf_lTensor
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T03:34:13.812087+00:00
-- url     : https://prove2.me/theorems/34ec9b0e-e037-51cf-a2c4-6749ef96aedb
-- title:
--   Lattice Variant: det mx Of l Tensor
-- statement:
--   The Lattice Variant construction uses the det mx Of l Tensor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LinearIndependentSmulOfNeZero.lean#L1031-L1035
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LinearIndependentSmulOfNeZero.lean#L1031-L1035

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
open Formalism.MainNotions.IntegralHeckeForms (IsLatIn)
open Formalism.MainNotions.BlochKatoReduction.Gen (nval)
variable {O Fm : Type} [CommRing O] [AddCommGroup Fm] [Module O Fm]
  {B : Submodule O Fm} {d : ℕ} (β : Module.Basis (Fin d) O B)
variable {Λ : Type} [CommRing Λ] [Algebra O Λ] [Module.Flat O Λ]

theorem Formalism.MainNotions.LatticeVariant.det_mxOf_lTensor {Λ' : Type} [CommRing Λ'] [Algebra O Λ'] [Module.Flat O Λ'] (φ : Λ →ₐ[O] Λ')
    {w : Fin d → Fm ⊗[O] Λ} (h : ∀ a, IntIn B Λ (w a)) :
    (mxOf β Λ' (fun a => φ.toLinearMap.lTensor Fm (w a))).det = φ (mxOf β Λ w).det := by sorry
