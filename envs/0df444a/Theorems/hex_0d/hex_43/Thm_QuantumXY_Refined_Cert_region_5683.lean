-- Prove2me | Theorems.hex_0d.hex_43.Thm_QuantumXY_Refined_Cert_region_5683
-- name    : QuantumXY.Refined.Cert.region_5683
-- status  : Proved
-- author  : @alingalatan
-- created : 2026-12-18T20:15:06.775646+00:00
-- url     : https://prove2.me/theorems/0d431694-02a8-51e7-ad08-ef5faeb63d9a
-- title:
--   Quantum XY subdivision certificate for region 5683
-- statement:
--   Write $B$ for the following closed box in the five coordinates $(1+t,y,v,q,r)$, with integer endpoints measured in millionths.
--   $$
--   10^6 B=[1500000,2000000]\times [0,1000000]\times [0,1000000]\times [0,500000]\times [0,1000000].
--   $$
--   The integer subdivision predicate $\operatorname{Cover}(B)$ holds. In other words, the box admits a finite subdivision whose terminal witnesses pass the reference integer tests from §7 of [Galatan, v2](https://doi.org/10.5281/zenodo.25395811). This statement concerns the certificate itself. The real-variable soundness theorem separately interprets each accepted test.
--
--   This region is the output of join 5683 in the published subdivision.
-- source:
--   https://github.com/agalatan/grothendieck-lean/blob/2decf449377343afd36c916ceda629c9c2805a48/quantum-xy/QuantumXY/FullCover.lean#L17070-L17071

import Definitions.hex_09.hex_ef.Def_QuantumXYIntegerCheck
open QuantumXY.Refined.Cert

theorem QuantumXY.Refined.Cert.region_5683 : Cover ⟨1500000,2000000,0,1000000,0,1000000,0,500000,0,1000000⟩ := by sorry
