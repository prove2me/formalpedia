-- Prove2me | Theorems.hex_0e.hex_16.Thm_GlobalTheory_Morita_MatrixUnits_cornerPart_span_image
-- name    : GlobalTheory.Morita.MatrixUnits.cornerPart_span_image
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:56:18.195667+00:00
-- url     : https://prove2.me/theorems/0e16b40b-c698-5eaf-a79d-c96f866ca7d1
-- title:
--   Matrix Units: corner Part span image
-- statement:
--   The Matrix Units construction uses the corner Part span image property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpanEqTopIffDense.lean#L236-L254
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpanEqTopIffDense.lean#L236-L254

import Mathlib
import Definitions.hex_80.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanEqTopIffDense
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.Morita GlobalTheory.Morita.MatrixUnits
variable {R : Type*} [CommRing R] {N : Type*} [AddCommGroup N] [Module R N]
  {ι : Type*} [Fintype ι] [DecidableEq ι] (U : MatrixUnits R N ι)
variable {σ : R →+* R} (F : N →ₛₗ[σ] N)

theorem GlobalTheory.Morita.MatrixUnits.cornerPart_span_image (a : ι) (hF : ∀ i j x, F (U.E i j x) = U.E i j (F x)) {L : Submodule R N}
    (hL : U.IsStable L) :
    U.cornerPart a (Submodule.span R (F '' L)) =
      Submodule.span R (U.cornerMap F a hF '' U.cornerPart a L) := by sorry
