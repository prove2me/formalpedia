-- Prove2me | Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308
-- name    : P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T05:12:30.783796+00:00
-- url     : https://prove2.me/theorems/25b4905f-3566-42bf-8299-797178f1310d
-- title:
--   P2 M Global Theory exists etale lift of is Separable  dcb8f7dde308: P2 M Global Theory exists etale lift of is Separable  dcb8f7dde308
-- statement:
--   The P2 M Global Theory exists etale lift of is Separable  dcb8f7dde308 construction uses the P2 M Global Theory exists etale lift of is Separable  dcb8f7dde308 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsEquivalenceFiniteEtaleBaseChangeResidueField.lean#L113-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsEquivalenceFiniteEtaleBaseChangeResidueField.lean#L113-L168

import Mathlib
import Definitions.hex_bd.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteMaximalSpectrumOfFiniteOfIsLocalRing
import Definitions.hex_79.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsEquivalenceFiniteEtaleBaseChangeResidueField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory
open IsLocalRing Polynomial TensorProduct

theorem P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308.{u} (R : Type u) (L : Type*) [CommRing R] [IsLocalRing R]
    [Field L] [Algebra (ResidueField R) L] [Module.Finite (ResidueField R) L]
    [Algebra.IsSeparable (ResidueField R) L] :
    ∃ (A : Type u) (_ : CommRing A) (_ : Algebra R A), Module.Finite R A ∧ Algebra.Etale R A ∧
      IsLocalRing A ∧ Nonempty (ResidueField R ⊗[R] A ≃ₐ[ResidueField R] L) := by sorry

alias «GlobalTheory».«exists_etale_lift_of_isSeparable».«» := P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308
