-- Prove2me | Theorems.hex_2f.hex_c9.Thm_GlobalTheory_T_galoisStable_submodule_le_span_rational
-- name    : GlobalTheory.T.galoisStable_submodule_le_span_rational
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:57:23.776531+00:00
-- url     : https://prove2.me/theorems/2fc90a85-a694-424f-ac9c-ed6f6558cb7c
-- title:
--   T: galois Stable submodule le span rational
-- statement:
--   The T construction uses the galois Stable submodule le span rational property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/GaloisStableSubmoduleLeSpanRationalStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/GaloisStableSubmoduleLeSpanRationalStatement.lean#L7-L8

import Mathlib
import Definitions.hex_db.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_GaloisStableSubmoduleLeSpanRational
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_31.hex_52.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_GaloisStableSubmoduleLeSpanRationalStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.galoisStable_submodule_le_span_rational : ∀ (V κ : Type) [AddCommGroup V] [Module ℂ V] (b : Module.Basis κ ℂ V) (W : Submodule ℂ V), (∀ σ : ℂ ≃+* ℂ, ∀ w ∈ W, ∃ w' ∈ W, ∀ k, b.repr w' k = σ (b.repr w k)) → W ≤ Submodule.span ℂ {w | w ∈ W ∧ ∀ k, ∃ q : ℚ, b.repr w k = q} := by sorry
