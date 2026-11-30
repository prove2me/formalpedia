-- Prove2me | Theorems.hex_0a.hex_a6.Thm_GlobalTheory_ClassFin_GaloisDescent_le_span_rational
-- name    : GlobalTheory.ClassFin.GaloisDescent.le_span_rational
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:38:59.807777+00:00
-- url     : https://prove2.me/theorems/0aa6e739-d9af-5f31-b8be-04be636bbbe1
-- title:
--   Galois Descent: le span rational
-- statement:
--   The Galois Descent construction uses the le span rational property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/GaloisStableSubmoduleLeSpanRational.lean#L117-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/GaloisStableSubmoduleLeSpanRational.lean#L117-L120

import Mathlib
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_6b.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsRatOfForallComplexRingEquivFixedStatement
import Definitions.hex_db.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_GaloisStableSubmoduleLeSpanRational
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.ClassFin
open scoped Kronecker ComplexOrder TensorProduct
open GlobalTheory GlobalTheory.ClassFin GlobalTheory.ClassFin.GaloisDescent

theorem GlobalTheory.ClassFin.GaloisDescent.le_span_rational :
    ∀ (V κ : Type) [AddCommGroup V] [Module ℂ V] (b : Module.Basis κ ℂ V) (W : Submodule ℂ V), (∀ σ : ℂ ≃+* ℂ, ∀ w ∈ W, ∃ w' ∈ W, ∀ k, b.repr w' k = σ (b.repr w k)) → W ≤ Submodule.span ℂ {w | w ∈ W ∧ ∀ k, ∃ q : ℚ, b.repr w k = q} := by sorry
