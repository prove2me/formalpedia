-- Prove2me | Theorems.hex_07.hex_44.Thm_GreedyUniformity_mixedSpiderNoncenterOrderCertificate_iff_pattern_not_first
-- name    : GreedyUniformity.mixedSpiderNoncenterOrderCertificate_iff_pattern_not_first
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T19:11:40.132612+00:00
-- url     : https://prove2.me/theorems/07442039-f1c0-5d4a-b74e-73f8db53d679
-- title:
--   Greedy Uniformity: mixed Spider Noncenter Order Certificate iff pattern not first
-- statement:
--   Compact form of the non-centre order certificate: fixed arm pattern and
--   failure of the corresponding centre-first exceptional event.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderFibreCount.lean#L112-L153
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderFibreCount.lean#L112-L153

module
public import Definitions.hex_25.hex_38.Def_GreedyUniformity_MixedSpiderExceptional
public import Definitions.hex_80.hex_2e.Def_GreedyUniformity_MixedSpiderFibreCount
set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
open MixedSpiderVertex
variable {k l : ℕ}

theorem GreedyUniformity.mixedSpiderNoncenterOrderCertificate_iff_pattern_not_first
    (S : Finset (Fin k)) {order : List (MixedSpiderVertex k l)} :
    MixedSpiderNoncenterOrderCertificate S order ↔
      IsVertexOrder order ∧
        mixedSpiderArmPattern order = S ∧
        firstInFinset (mixedSpiderRelevant (l := l) S)
          (mixedSpiderRelevant_nonempty S) order ≠ center := by sorry
