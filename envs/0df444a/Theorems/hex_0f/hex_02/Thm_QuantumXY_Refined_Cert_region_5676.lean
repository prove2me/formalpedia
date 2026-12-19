-- Prove2me | Theorems.hex_0f.hex_02.Thm_QuantumXY_Refined_Cert_region_5676
-- name    : QuantumXY.Refined.Cert.region_5676
-- status  : Proved
-- author  : @alingalatan
-- created : 2026-12-18T20:11:37.867802+00:00
-- url     : https://prove2.me/theorems/0f02b217-2cb9-5767-be4f-0596d3bece2f
-- title:
--   Quantum XY subdivision certificate for region 5676
-- statement:
--   Write $B$ for the following closed box in the five coordinates $(1+t,y,v,q,r)$, with integer endpoints measured in millionths.
--   $$
--   10^6 B=[1500000,2000000]\times [500000,1000000]\times [500000,1000000]\times [437500,500000]\times [375000,1000000].
--   $$
--   The integer subdivision predicate $\operatorname{Cover}(B)$ holds. In other words, the box admits a finite subdivision whose terminal witnesses pass the reference integer tests from §7 of [Galatan, v2](https://doi.org/10.5281/zenodo.25395811). This statement concerns the certificate itself. The real-variable soundness theorem separately interprets each accepted test.
--
--   This region is the output of join 5676 in the published subdivision.
-- source:
--   https://github.com/agalatan/grothendieck-lean/blob/2decf449377343afd36c916ceda629c9c2805a48/quantum-xy/QuantumXY/FullCover.lean#L17049-L17050

import Definitions.hex_09.hex_ef.Def_QuantumXYIntegerCheck
open QuantumXY.Refined.Cert

theorem QuantumXY.Refined.Cert.region_5676 : Cover ⟨1500000,2000000,500000,1000000,500000,1000000,437500,500000,375000,1000000⟩ := by sorry
