-- Prove2me | Theorems.hex_10.hex_60.Thm_QuantumXY_Refined_Cert_region_5427
-- name    : QuantumXY.Refined.Cert.region_5427
-- status  : Proved
-- author  : @alingalatan
-- created : 2026-12-18T20:08:37.449674+00:00
-- url     : https://prove2.me/theorems/10607809-b1f7-591a-92ff-d2f4c19c8f20
-- title:
--   Quantum XY subdivision certificate for region 5427
-- statement:
--   Write $B$ for the following closed box in the five coordinates $(1+t,y,v,q,r)$, with integer endpoints measured in millionths.
--   $$
--   10^6 B=[1500000,1562500]\times [500000,625000]\times [500000,625000]\times [468750,500000]\times [437500,1000000].
--   $$
--   The integer subdivision predicate $\operatorname{Cover}(B)$ holds. In other words, the box admits a finite subdivision whose terminal witnesses pass the reference integer tests from §7 of [Galatan, v2](https://doi.org/10.5281/zenodo.25395811). This statement concerns the certificate itself. The real-variable soundness theorem separately interprets each accepted test.
--
--   This region is the output of join 5427 in the published subdivision.
-- source:
--   https://github.com/agalatan/grothendieck-lean/blob/2decf449377343afd36c916ceda629c9c2805a48/quantum-xy/QuantumXY/FullCover.lean#L16302-L16303

import Definitions.hex_09.hex_ef.Def_QuantumXYIntegerCheck
open QuantumXY.Refined.Cert

theorem QuantumXY.Refined.Cert.region_5427 : Cover ⟨1500000,1562500,500000,625000,500000,625000,468750,500000,437500,1000000⟩ := by sorry
