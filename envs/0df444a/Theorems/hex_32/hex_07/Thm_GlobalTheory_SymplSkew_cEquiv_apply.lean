-- Prove2me | Theorems.hex_32.hex_07.Thm_GlobalTheory_SymplSkew_cEquiv_apply
-- name    : GlobalTheory.SymplSkew.cEquiv_apply
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:23:33.236363+00:00
-- url     : https://prove2.me/theorems/32075fd1-3c65-5d05-bc41-2abf13a1d414
-- title:
--   Sympl Skew: c Equiv apply
-- statement:
--   The Sympl Skew construction uses the c Equiv apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicSymplecticTraceFormAlternatingSwap.lean#L27-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicSymplecticTraceFormAlternatingSwap.lean#L27-L31

import Mathlib
import Definitions.hex_ad.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InfPartFPlaceIdem
import Definitions.hex_9a.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSymplecticTraceFormAlternatingSwap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF
open GlobalTheory GlobalTheory.SymplSkew
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.SymplSkew.cEquiv_apply (σ : E →ₐ[F] E) (hσ : ∀ e, σ (σ e) = e) (z : AEF F E) : cEquiv σ hσ z = cAF σ z := by sorry
