-- Prove2me | Theorems.hex_17.hex_41.Thm_GlobalTheory_PrimLift_exists_ball_primitive
-- name    : GlobalTheory.PrimLift.exists_ball_primitive
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:10:10.996036+00:00
-- url     : https://prove2.me/theorems/1741e4c0-0863-4643-8708-fa61e5f4d1a5
-- title:
--   Prim Lift: exists ball primitive
-- statement:
--   The Prim Lift construction uses the exists ball primitive property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPrimitiveClosedOneForm.lean#L30-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPrimitiveClosedOneForm.lean#L30-L37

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

theorem GlobalTheory.PrimLift.exists_ball_primitive {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {U : Set V} (w : V → V →L[ℝ] ℂ) (hU : IsOpen U) (hw : ContDiffOn ℝ 1 w U)
    (hsymm : ∀ a ∈ U, ∀ x y : V, fderiv ℝ w a x y = fderiv ℝ w a y x) (a : V) (ha : a ∈ U) :
    ∃ r > 0, ball a r ⊆ U ∧ ∃ f : V → ℂ, ∀ y ∈ ball a r, HasFDerivAt f (w y) y := by sorry
