-- Prove2me | Theorems.hex_38.hex_2b.Thm_GlobalTheory_SpanRing_inRing_sum
-- name    : GlobalTheory.SpanRing.inRing_sum
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T11:13:39.800052+00:00
-- url     : https://prove2.me/theorems/382b784d-6241-59d0-8de9-bfe458c02154
-- title:
--   Span Ring: in Ring sum
-- statement:
--   The Span Ring construction uses the in Ring sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemSpanRingCornerIdealModuleIff.lean#L112-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemSpanRingCornerIdealModuleIff.lean#L112-L118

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
variable {Γ X A : Type} [Group Γ] [CommRing A] {n : ℕ}
  (T : Subalgebra A (X → A)) (rep : X → (Γ →* GL (Fin n) A))
variable {T rep}

theorem GlobalTheory.SpanRing.inRing_sum {ι : Type} (s : Finset ι)
    {a : ι → X → Matrix (Fin n) (Fin n) A}
    (ha : ∀ k ∈ s, _root_.GlobalTheory.IndefiniteRowSideFullHecke.CongruenceModuleMatrices.InRing T rep (a k)) :
    _root_.GlobalTheory.IndefiniteRowSideFullHecke.CongruenceModuleMatrices.InRing T rep (∑ k ∈ s, a k) := by sorry
