-- Prove2me | Theorems.hex_33.hex_f4.Thm_GlobalTheory_IotaDet_alt_change
-- name    : GlobalTheory.IotaDet.alt_change
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T10:43:02.785359+00:00
-- url     : https://prove2.me/theorems/33f4211a-38c7-5d0b-83f2-305bf6069254
-- title:
--   Iota Det: alt change
-- statement:
--   The Iota Det construction uses the alt change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TiltLatticeBoundSecond.lean#L10-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TiltLatticeBoundSecond.lean#L10-L35

import Mathlib
import Definitions.hex_84.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SandwichMaps
import Definitions.hex_c3.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FontaineAinfLocalDomainXiAdicOrderStatement
import Definitions.hex_14.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmulMemRange
import Definitions.hex_9c.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharmatrixBlockDiagonal
import Definitions.hex_57.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TiltLatticeBoundSecond
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open WittVector Ideal Matrix GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps
open GlobalTheory GlobalTheory.IotaDet

theorem GlobalTheory.IotaDet.alt_change {C W X : Type} [Field C] [AddCommGroup W] [Module C W] [AddCommGroup X]
    [Module C X] {N : ℕ} (f : W [⋀^Fin N]→ₗ[C] X) (U : Submodule C W) [FiniteDimensional C U]
    (S : Finset (Fin N)) (hS : Module.finrank C U ≤ S.card) (v w : Fin N → W)
    (h1 : ∀ i ∈ S, w i = v i) (h2 : ∀ i ∈ S, v i ∈ U) (h3 : ∀ i, w i - v i ∈ U) : f w = f v := by sorry
