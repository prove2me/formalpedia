-- Prove2me | Theorems.hex_2d.hex_7c.Thm_GlobalTheory_IndLineGL_jacquet_detPair_eq_smul
-- name    : GlobalTheory.IndLineGL.jacquet_detPair_eq_smul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T15:06:24.264503+00:00
-- url     : https://prove2.me/theorems/2d7c16f2-7b19-5677-9f72-b0dd9ccf5a3b
-- title:
--   Ind Line GL: jacquet det Pair eq smul
-- statement:
--   The Ind Line GL construction uses the jacquet det Pair eq smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CellFunctorDeterminantPairEquiv.lean#L227-L233
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CellFunctorDeterminantPairEquiv.lean#L227-L233

import Mathlib
import Definitions.hex_81.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlCastRfl
import Definitions.hex_ae.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsIrreducibleSecondFactorOfIrreducibleProduct
import Definitions.hex_a0.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellFunctorDeterminantPairEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndLineGL
open GlobalTheory.SmGL GlobalTheory.PRep
open scoped TensorProduct
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.IndLineGL.jacquet_detPair_eq_smul (a a' : ℕ) (α₀ β₀ : kˣ →* ℂˣ) (N : Subgroup (Levi k (Two (Fin a) (Fin a'))))
    (w : Jacquet (detPair k a a' α₀ β₀) N) :
    ∃ t : ℂ, w = t • Submodule.Quotient.mk ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) := by sorry
