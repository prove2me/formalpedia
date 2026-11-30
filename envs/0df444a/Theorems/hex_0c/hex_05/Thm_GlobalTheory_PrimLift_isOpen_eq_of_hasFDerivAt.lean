-- Prove2me | Theorems.hex_0c.hex_05.Thm_GlobalTheory_PrimLift_isOpen_eq_of_hasFDerivAt
-- name    : GlobalTheory.PrimLift.isOpen_eq_of_hasFDerivAt
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:09:47.235804+00:00
-- url     : https://prove2.me/theorems/0c05446b-4a52-5839-be6a-bfd8251268f4
-- title:
--   Prim Lift: is Open eq of has FDeriv At
-- statement:
--   The Prim Lift construction uses the is Open eq of has FDeriv At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPrimitiveClosedOneForm.lean#L10-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPrimitiveClosedOneForm.lean#L10-L28

import Mathlib
import Definitions.hex_8e.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenGraph
import Definitions.hex_9f.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSpaceCoveringMapStatement
import Definitions.hex_2d.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLiftGlobalPrimitiveStatement
import Definitions.hex_ce.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPrimitiveClosedOneForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.PrimLift
open Metric Set Topology

theorem GlobalTheory.PrimLift.isOpen_eq_of_hasFDerivAt {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (w : V → V →L[ℝ] ℂ) {O : Set V} {f g : V → ℂ} (hO : IsOpen O)
    (hf : ∀ y ∈ O, HasFDerivAt f (w y) y) (hg : ∀ y ∈ O, HasFDerivAt g (w y) y) :
    IsOpen {y | y ∈ O ∧ f y = g y} := by sorry
