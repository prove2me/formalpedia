-- Prove2me | Theorems.hex_30.hex_aa.Thm_UpperTheory_GalS_Dbl_span_mul_mem
-- name    : UpperTheory.GalS.Dbl.span_mul_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:49:53.975443+00:00
-- url     : https://prove2.me/theorems/30aa1321-6e4b-45f1-93f1-3ba1911614f4
-- title:
--   Dbl: span mul mem
-- statement:
--   The Dbl construction uses the span mul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/TypeConditions/SpanMulMem.lean#L9-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/TypeConditions/SpanMulMem.lean#L9-L16

import Mathlib
import Definitions.hex_2f.hex_9e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_SpanMulMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.GalS UpperTheory.GalS.Dbl
open Polynomial Matrix

theorem UpperTheory.GalS.Dbl.span_mul_mem {R P Γ : Type} [CommRing R] [Ring P] [Algebra R P] [Monoid Γ] (Φ : Γ →* P) {p q : P}
    (hp : p ∈ Submodule.span R (Set.range Φ)) (hq : q ∈ Submodule.span R (Set.range Φ)) :
    p * q ∈ Submodule.span R (Set.range Φ) := by sorry
