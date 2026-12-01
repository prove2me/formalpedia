-- Prove2me | Theorems.hex_0f.hex_c7.Thm_GreedyUniformity_greedyOutput_mixedSpiderNoncenter_iff
-- name    : GreedyUniformity.greedyOutput_mixedSpiderNoncenter_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T19:07:13.068775+00:00
-- url     : https://prove2.me/theorems/0fc77326-85fa-5150-a4b2-505d37c49500
-- title:
--   Greedy Uniformity: greedy Output mixed Spider Noncenter iff
-- statement:
--   Greedy-output form of the non-centre order certificate.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderCertificate.lean#L128-L135
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderCertificate.lean#L128-L135

module
public import Definitions.hex_86.hex_02.Def_GreedyUniformity_MixedSpiderTuned
public import Definitions.hex_f9.hex_d4.Def_GreedyUniformity_MixedSpiderCertificate
set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
open MixedSpiderVertex
variable {k l : ℕ}

theorem GreedyUniformity.greedyOutput_mixedSpiderNoncenter_iff
    (hl : 0 < l) (S : Finset (Fin k))
    {order : List (MixedSpiderVertex k l)} (horder : IsVertexOrder order) :
    greedyOutput (mixedSpider k l) order =
        mixedSpiderNoncenterSet (l := l) S ↔
      MixedSpiderNoncenterOrderCertificate S order := by sorry
