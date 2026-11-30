-- Prove2me | Theorems.hex_09.hex_27.Thm_GlobalTheory_SpanRing_InMatrixCongruenceModule_inRing
-- name    : GlobalTheory.SpanRing.InMatrixCongruenceModule.inRing
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T02:07:10.521886+00:00
-- url     : https://prove2.me/theorems/09275b4b-e152-5cec-99b4-addc0514fd27
-- title:
--   In Matrix Congruence Module: in Ring
-- statement:
--   The In Matrix Congruence Module construction uses the in Ring property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemSpanRingCornerIdealModuleIff.lean#L221-L227
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemSpanRingCornerIdealModuleIff.lean#L221-L227

import Mathlib
import Definitions.hex_e6.hex_13.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ResidualConstruction
import Definitions.hex_59.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemSpanRingCornerIdealModuleIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SpanRing
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N GlobalTheory.IndefiniteRowSideFullHecke.CongruenceModuleMatrices
variable {Γ X A : Type} [Group Γ] [CommRing A] {n : ℕ}
  (T : Subalgebra A (X → A)) (rep : X → (Γ →* GL (Fin n) A))
variable {T rep}
variable (T rep)
variable {T rep}
variable {Γ X A : Type} [Group Γ] [CommRing A] {n : ℕ}
  (T : Subalgebra A (X → A)) (rep : X → (Γ →* GL (Fin n) A))
variable {T rep}
variable (T rep)
variable {T rep}

theorem GlobalTheory.SpanRing.InMatrixCongruenceModule.inRing {π : X}
    {e s : X → Matrix (Fin n) (Fin n) A} (he : _root_.GlobalTheory.IndefiniteRowSideFullHecke.CongruenceModuleMatrices.InRing T rep e)
    (hs : _root_.GlobalTheory.IndefiniteRowSideFullHecke.CongruenceModuleMatrices.InMatrixCongruenceModule T rep π e s) : _root_.GlobalTheory.IndefiniteRowSideFullHecke.CongruenceModuleMatrices.InRing T rep s := by sorry
