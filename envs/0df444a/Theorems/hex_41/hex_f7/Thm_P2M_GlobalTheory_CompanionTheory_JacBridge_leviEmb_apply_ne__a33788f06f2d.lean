-- Prove2me | Theorems.hex_41.hex_f7.Thm_P2M_GlobalTheory_CompanionTheory_JacBridge_leviEmb_apply_ne__a33788f06f2d
-- name    : P2M_GlobalTheory_CompanionTheory_JacBridge_leviEmb_apply_ne__a33788f06f2d
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T11:16:10.150754+00:00
-- url     : https://prove2.me/theorems/41f7ffe3-8de4-5506-8cd6-93d3de86a66d
-- title:
--   P2 M Global Theory Companion Theory Jac Bridge levi Emb apply ne  a33788f06f2d: P2 M Global Theory Companion Theory Jac Bridge levi Emb apply ne  a33788f06f2d
-- statement:
--   The P2 M Global Theory Companion Theory Jac Bridge levi Emb apply ne  a33788f06f2d construction uses the P2 M Global Theory Companion Theory Jac Bridge levi Emb apply ne  a33788f06f2d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/JacquetModuleDeterminantTwist.lean#L118-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/JacquetModuleDeterminantTwist.lean#L118-L122

import Mathlib
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_26.hex_1e.Def_GroundTheory_AutomorphicForms_GeometricLemma
import Definitions.hex_57.hex_67.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetModuleDeterminantTwist
import Theorems.hex_f1.hex_18.Thm_GroundTheory_Automorphic_Iwasawa_mem_blockUpper
import Theorems.hex_ec.hex_d2.Thm_GroundTheory_Automorphic_Measures_coe_parabolicCoord_symm_single
import Theorems.hex_7f.hex_c2.Thm_GroundTheory_Automorphic_Measures_modularCharacter_blockUpper
import Theorems.hex_77.hex_b4.Thm_GroundTheory_Automorphic_Measures_mul_single_mul_apply
import Theorems.hex_09.hex_78.Thm_GroundTheory_Automorphic_Parabolic_mem_unipotentRadical

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.JacBridge
open GlobalTheory.SmGL Matrix
open scoped Kronecker
open GroundTheory.Automorphic.Parabolic (levi jacquetRep JacquetModule sqrtModular invSqrtModular leviIncl unipotentRadical
  jacquetRep_mk mem_unipotentRadical)
open GroundTheory.Automorphic.Iwasawa (blockUpper mem_blockUpper)
open GroundTheory.Automorphic.Measures (adLie parabolicCoord ParabolicIndex coe_adLie coe_parabolicCoord_symm_single
  mul_single_mul_apply modularCharacter_blockUpper)
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {β' : Type} [Fintype β'] [LinearOrder β'] {m' : β' → Type} [∀ j, Fintype (m' j)]
  [∀ j, DecidableEq (m' j)] {N : ℕ}

theorem P2M_GlobalTheory_CompanionTheory_JacBridge_leviEmb_apply_ne__a33788f06f2d (e' : (Σ j, m' j) ≃ Fin N) (g : Levi k m') {x y : Fin N}
    (h : blk e' x ≠ blk e' y) : (leviEmb k e' g : Matrix (Fin N) (Fin N) k) x y = 0 := by sorry

alias «GlobalTheory».«CompanionTheory».«JacBridge».«leviEmb_apply_ne'» := P2M_GlobalTheory_CompanionTheory_JacBridge_leviEmb_apply_ne__a33788f06f2d
