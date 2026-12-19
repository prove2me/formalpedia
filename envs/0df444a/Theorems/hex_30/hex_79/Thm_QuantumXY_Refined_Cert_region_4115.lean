-- Prove2me | Theorems.hex_30.hex_79.Thm_QuantumXY_Refined_Cert_region_4115
-- name    : QuantumXY.Refined.Cert.region_4115
-- status  : Proved
-- author  : @alingalatan
-- created : 2026-12-18T20:06:42.256484+00:00
-- url     : https://prove2.me/theorems/3079e2a2-75e5-52ad-8ede-7cbb674f82b9
-- title:
--   Quantum XY subdivision certificate for region 4115
-- statement:
--   Write $B$ for the following closed box in the five coordinates $(1+t,y,v,q,r)$, with integer endpoints measured in millionths.
--   $$
--   10^6 B=[1500000,2000000]\times [0,1000000]\times [500000,750000]\times [406250,437500]\times [375000,1000000].
--   $$
--   The integer subdivision predicate $\operatorname{Cover}(B)$ holds. In other words, the box admits a finite subdivision whose terminal witnesses pass the reference integer tests from §7 of [Galatan, v2](https://doi.org/10.5281/zenodo.25395811). This statement concerns the certificate itself. The real-variable soundness theorem separately interprets each accepted test.
--
--   This region is the output of join 4115 in the published subdivision.
-- source:
--   https://github.com/agalatan/grothendieck-lean/blob/2decf449377343afd36c916ceda629c9c2805a48/quantum-xy/QuantumXY/FullCover.lean#L12366-L12367

import Definitions.hex_09.hex_ef.Def_QuantumXYIntegerCheck
open QuantumXY.Refined.Cert

theorem QuantumXY.Refined.Cert.region_4115 : Cover ⟨1500000,2000000,0,1000000,500000,750000,406250,437500,375000,1000000⟩ := by sorry
