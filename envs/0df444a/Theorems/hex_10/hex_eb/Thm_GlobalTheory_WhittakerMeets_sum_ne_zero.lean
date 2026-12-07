-- Prove2me | Theorems.hex_10.hex_eb.Thm_GlobalTheory_WhittakerMeets_sum_ne_zero
-- name    : GlobalTheory.WhittakerMeets.sum_ne_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:24:22.18029+00:00
-- url     : https://prove2.me/theorems/10ebbcb2-b0cc-540c-853a-b08ffbf0cf11
-- title:
--   Whittaker Meets: sum ne zero
-- statement:
--   The Whittaker Meets construction uses the sum ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GoodIdempotentIrreducibleCharacterGenericSumNeZe.lean#L58-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GoodIdempotentIrreducibleCharacterGenericSumNeZe.lean#L58-L84

import Mathlib
import Definitions.hex_2d.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ConcreteTwistFrameExtraExcludedOverSmallPrimes
import Definitions.hex_cd.hex_39.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_ExpDefs
import Definitions.hex_19.hex_c2.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_RingHomOfBaseOrderToFraction
import Definitions.hex_d1.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IrreducibleCharacterGoodIdempotentCuspidalProduc
import Definitions.hex_54.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericMultOneDimOf
import Definitions.hex_1b.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WhittakerSpaceDimParabolicInductionCuspidalEqOneStatement
import Definitions.hex_10.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodIdempotentIrreducibleCharacterGenericSumNeZe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions GlobalTheory.HeightCounting
noncomputable section
open GlobalTheory GlobalTheory.WhittakerMeets
open Formalism.L2.DIV GlobalTheory.FinGL

theorem GlobalTheory.WhittakerMeets.sum_ne_zero : ∀ (D : D7), GrpSide D → ∀ [Fintype (G0g D.nd)] (U : Subgroup (G0g D.nd)) [Fintype U], U = Formalism.L2.NX.Uup (fun kv : (Σ k : Fin 2, D.nd.PlG k) => D.host.g kv.1) D.R.r → ∀ ψ : U →* ℂˣ, Formalism.L2.NX.IsStdGeneric (fun kv : (Σ k : Fin 2, D.nd.PlG k) => D.host.g kv.1) D.R.r ψ → 2 ≤ D.R.r → ∀ χ : G0g D.nd → ℂ, Formalism.L2.NT.IsIrrChar χ → ∑ g, D.ntypes.e0.coeff g * χ g = χ 1 → ∑ u : U, χ u * (((ψ u)⁻¹ : ℂˣ) : ℂ) ≠ 0 := by sorry
