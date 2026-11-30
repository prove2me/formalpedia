-- Prove2me | Theorems.hex_3e.hex_5f.Thm_GlobalTheory_CompanionTheory_CellOff_relDeltaHalf_eq_one
-- name    : GlobalTheory.CompanionTheory.CellOff.relDeltaHalf_eq_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T21:53:27.410133+00:00
-- url     : https://prove2.me/theorems/3e5f3f01-84a6-528e-baa9-355ef8cadd27
-- title:
--   Cell Off: rel Delta Half eq one
-- statement:
--   The Cell Off construction uses the rel Delta Half eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CellFunctorNonscalarOffdiag.lean#L117-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CellFunctorNonscalarOffdiag.lean#L117-L148

import Mathlib
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_24.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellFunctorScalarUniformizer
import Definitions.hex_ee.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CentralExponentBoundOver
import Definitions.hex_e3.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CellFunctorNonscalarOffdiag
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL Matrix GlobalTheory.CellScalarTwo
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CellOff
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.CompanionTheory.CellOff.relDeltaHalf_eq_one (c : Bool → Bool → Type) [∀ i j, Fintype (c i j)]
    [∀ i j, DecidableEq (c i j)] (h₀ : IsEmpty (c false false)) (h₁ : IsEmpty (c true true))
    (q : ∀ i, Levi k (c i)) : relDeltaHalf k c q = 1 := by sorry
