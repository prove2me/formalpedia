-- Prove2me | Theorems.hex_3c.hex_5e.Thm_GlobalTheory_Mem_DivModel_ker_rational
-- name    : GlobalTheory.Mem.DivModel.ker_rational
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:49:47.742205+00:00
-- url     : https://prove2.me/theorems/3c5e4b36-bd6f-52ac-b135-5f7852755672
-- title:
--   Div Model: ker rational
-- statement:
--   The Div Model construction uses the ker rational property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExistsDivStage.lean#L47-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExistsDivStage.lean#L47-L101

import Mathlib
import Definitions.hex_0b.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NuInRange
import Definitions.hex_8c.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsDivStage
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.DivModel
open Formalism.BasicNotions NumberField IsDedekindDomain TensorProduct
variable {K : Type} [Field K] {V M ι : Type} [AddCommGroup V] [Module K V] [AddCommGroup M] [Module ℂ M]

theorem GlobalTheory.Mem.DivModel.ker_rational [Fintype ι] {J : Type} [Fintype J] (σ : K →+* ℂ) (e : V →ₛₗ[σ] M)
    (b : Module.Basis ι K V) (h : LinearIndependent ℂ (fun a => e (b a))) (N : J → M →ₗ[ℂ] M)
    (n : J → V →ₗ[K] V) (hn : ∀ j x, e (n j x) = N j (e x)) (φ : M)
    (hφ : φ ∈ Submodule.span ℂ (Set.range (fun a => e (b a)))) (h0 : ∀ j, N j φ = 0) :
    φ ∈ Submodule.span ℂ (e '' {x | ∀ j, n j x = 0}) := by sorry
