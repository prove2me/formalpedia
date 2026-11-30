-- Prove2me | Theorems.hex_2b.hex_d6.Thm_GlobalTheory_SpanRing_mem_spanRingCornerIdealModule_iff
-- name    : GlobalTheory.SpanRing.mem_spanRingCornerIdealModule_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T02:04:35.757102+00:00
-- url     : https://prove2.me/theorems/2bd65a73-2066-560d-82c4-28a21616a2bb
-- title:
--   Span Ring: mem span Ring Corner Ideal Module iff
-- statement:
--   The Span Ring construction uses the mem span Ring Corner Ideal Module iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemSpanRingCornerIdealModuleIff.lean#L171-L186
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemSpanRingCornerIdealModuleIff.lean#L171-L186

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
variable {Γ X A : Type} [Group Γ] [CommRing A] {n : ℕ}
  (T : Subalgebra A (X → A)) (rep : X → (Γ →* GL (Fin n) A))
variable {T rep}
variable (T rep)

theorem GlobalTheory.SpanRing.mem_spanRingCornerIdealModule_iff (π : X) (e s : X → Matrix (Fin n) (Fin n) A) :
    s ∈ _root_.GlobalTheory.SpanRing.spanRingCornerIdealModule T rep π e ↔ _root_.GlobalTheory.IndefiniteRowSideFullHecke.CongruenceModuleMatrices.InMatrixCongruenceModule T rep π e s := by sorry
