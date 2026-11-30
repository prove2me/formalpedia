-- Prove2me | Theorems.hex_02.hex_32.Thm_GlobalTheory_HilbGlue_comap_eq_ker_iff
-- name    : GlobalTheory.HilbGlue.comap_eq_ker_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:06:56.63852+00:00
-- url     : https://prove2.me/theorems/02322a02-3e3f-5157-8105-6a5c5bff1d9e
-- title:
--   Hilb Glue: comap eq ker iff
-- statement:
--   The Hilb Glue construction uses the comap eq ker iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ComapEqKerIff.lean#L125-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ComapEqKerIff.lean#L125-L137

import Mathlib
import Definitions.hex_d6.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHilbRep
import Definitions.hex_f0.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComapEqKerIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HilbGlue
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
variable {S Z : Scheme.{0}} (z : Z ⟶ S)
variable (r : ℕ)
variable {z r}
variable (z r)
variable {z r}

theorem GlobalTheory.HilbGlue.comap_eq_ker_iff {X Y V : Scheme.{0}} (m : X ⟶ Y) (I : Y.IdealSheafData) (v : V ⟶ X)
    [IsClosedImmersion v] : I.comap m = v.ker ↔ ∃ w : V ⟶ I.subscheme, IsPullback v w m I.subschemeι := by sorry
