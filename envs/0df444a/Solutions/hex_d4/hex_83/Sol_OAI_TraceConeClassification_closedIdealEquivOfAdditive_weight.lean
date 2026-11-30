-- Prove2me | solution 1 for OAI.TraceConeClassification.closedIdealEquivOfAdditive_weight
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-30T14:54:43.22766+00:00
-- url     : https://prove2.me/submissions/b47a8fa0-b408-4674-b93f-6632e6bcf116

import Definitions.hex_f1.hex_bb.Def_TraceIdealTransportIdealEquiv
import Theorems.hex_eb.hex_fc.Thm_OAI_TraceConeClassification_ExtendedTrace_idempotent_eq_weight

set_option autoImplicit false

open OAI OAI.TraceConeClassification

universe u v

variable {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable {B : Type v} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

theorem solution (e : ExtendedTrace A ≃ ExtendedTrace B)
    (he : ∀ τ σ, e (τ.add σ) = (e τ).add (e σ)) (I : ClosedIdeal A) :
    (closedIdealEquivOfAdditive e he I).weight = e I.weight :=
  ExtendedTrace.idempotent_eq_weight
    ((idempotentTraceEquiv e he) (closedIdealEquivIdempotent I)).2
