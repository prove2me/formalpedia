-- Prove2me | Theorems.hex_15.hex_61.Thm_GreedyUniformity_priorityCertificate_mixedSpiderNoncenter_iff
-- name    : GreedyUniformity.priorityCertificate_mixedSpiderNoncenter_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T19:06:57.573506+00:00
-- url     : https://prove2.me/theorems/15617034-8a57-5eac-a6cf-7dc00142c1c0
-- title:
--   Greedy Uniformity: priority Certificate mixed Spider Noncenter iff
-- statement:
--   The Greedy Uniformity construction uses the priority Certificate mixed Spider Noncenter iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderCertificate.lean#L33-L89
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderCertificate.lean#L33-L89

module
public import Definitions.hex_86.hex_02.Def_GreedyUniformity_MixedSpiderTuned
public import Definitions.hex_f9.hex_d4.Def_GreedyUniformity_MixedSpiderCertificate
set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
open MixedSpiderVertex
variable {k l : ℕ}

theorem GreedyUniformity.priorityCertificate_mixedSpiderNoncenter_iff
    (hl : 0 < l) (S : Finset (Fin k))
    (order : List (MixedSpiderVertex k l)) :
    PriorityCertificate (mixedSpider k l)
        (mixedSpiderNoncenterSet (l := l) S) order ↔
      MixedSpiderNoncenterOrderCertificate S order := by sorry
