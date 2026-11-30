-- Prove2me | Theorems.hex_06.hex_9f.Thm_GlobalTheory_Morita_ofModule_E
-- name    : GlobalTheory.Morita.ofModule_E
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T04:41:15.881052+00:00
-- url     : https://prove2.me/theorems/069fb0d4-966f-4d20-990d-fd5f04d2d606
-- title:
--   Morita: of Module E
-- statement:
--   The Morita construction uses the of Module E property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpanEqTopIffDense.lean#L92-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpanEqTopIffDense.lean#L92-L93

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
open GlobalTheory GlobalTheory.Morita
variable {R : Type*} [CommRing R] {N : Type*} [AddCommGroup N] [Module R N]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem GlobalTheory.Morita.ofModule_E [Module (Matrix ι ι R) N] [IsScalarTower R (Matrix ι ι R) N] (i j : ι) (x : N) :
    (ofModule (R := R)).E i j x = Matrix.single i j (1 : R) • x := by sorry
