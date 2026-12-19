-- Prove2me | Theorems.hex_45.hex_2a.Thm_QuantumXY_Refined_Cert_region_4460
-- name    : QuantumXY.Refined.Cert.region_4460
-- status  : Proved
-- author  : @alingalatan
-- created : 2026-12-18T20:07:06.395987+00:00
-- url     : https://prove2.me/theorems/452a94e2-2840-5e1d-97a9-9e9082edd442
-- title:
--   Quantum XY subdivision certificate for region 4460
-- statement:
--   Write $B$ for the following closed box in the five coordinates $(1+t,y,v,q,r)$, with integer endpoints measured in millionths.
--   $$
--   10^6 B=[1500000,1625000]\times [500000,750000]\times [250000,500000]\times [468750,500000]\times [437500,1000000].
--   $$
--   The integer subdivision predicate $\operatorname{Cover}(B)$ holds. In other words, the box admits a finite subdivision whose terminal witnesses pass the reference integer tests from §7 of [Galatan, v2](https://doi.org/10.5281/zenodo.25395811). This statement concerns the certificate itself. The real-variable soundness theorem separately interprets each accepted test.
--
--   This region is the output of join 4460 in the published subdivision.
-- source:
--   https://github.com/agalatan/grothendieck-lean/blob/2decf449377343afd36c916ceda629c9c2805a48/quantum-xy/QuantumXY/FullCover.lean#L13401-L13402

import Definitions.hex_09.hex_ef.Def_QuantumXYIntegerCheck
open QuantumXY.Refined.Cert

theorem QuantumXY.Refined.Cert.region_4460 : Cover ⟨1500000,1625000,500000,750000,250000,500000,468750,500000,437500,1000000⟩ := by sorry
