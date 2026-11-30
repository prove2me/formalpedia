-- Prove2me | Theorems.hex_30.hex_d5.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Flat_HTL_eq_zero_of_forall_om__2bb2fbfa9b0d
-- name    : P2M_GlobalTheory_CompanionTheory_Ar_Flat_HTL_eq_zero_of_forall_om__2bb2fbfa9b0d
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T10:30:43.500817+00:00
-- url     : https://prove2.me/theorems/30d5f6da-2221-5186-9c26-3535594a41f9
-- title:
--   P2 M Global Theory Companion Theory Ar Flat HTL eq zero of forall om  2bb2fbfa9b0d: P2 M Global Theory Companion Theory Ar Flat HTL eq zero of forall om  2bb2fbfa9b0d
-- statement:
--   The P2 M Global Theory Companion Theory Ar Flat HTL eq zero of forall om  2bb2fbfa9b0d construction uses the P2 M Global Theory Companion Theory Ar Flat HTL eq zero of forall om  2bb2fbfa9b0d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HodgeTateChartDualAction.lean#L8-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HodgeTateChartDualAction.lean#L8-L21

import Mathlib
import Definitions.hex_f9.hex_26.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsExtendLin
import Definitions.hex_3e.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeTateChartDualAction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.HTL
open Module NumberField GlobalTheory.CompanionTheory.Ar.HT GlobalTheory.CompanionTheory.Ar.Flat

theorem P2M_GlobalTheory_CompanionTheory_Ar_Flat_HTL_eq_zero_of_forall_om__2bb2fbfa9b0d {A K : Type} [CommRing A] [Field K] [Algebra A K] [CharZero K] {E : Type} [Field E]
    [NumberField E] {c : E ≃+* E} {p R N : ℕ} [Fact p.Prime] {Li : Type} [AddCommGroup Li] [Module K Li]
    (D : HTChart A K c p R N (Module.Dual K Li)) {e : Li} (he : ∀ w ∈ D.om', w e = 0) : e = 0 := by sorry

alias «GlobalTheory».«CompanionTheory».«Ar».«Flat».«HTL».«eq_zero_of_forall_om'» := P2M_GlobalTheory_CompanionTheory_Ar_Flat_HTL_eq_zero_of_forall_om__2bb2fbfa9b0d
