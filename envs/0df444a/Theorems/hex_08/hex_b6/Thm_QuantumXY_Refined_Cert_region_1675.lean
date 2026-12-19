-- Prove2me | Theorems.hex_08.hex_b6.Thm_QuantumXY_Refined_Cert_region_1675
-- name    : QuantumXY.Refined.Cert.region_1675
-- status  : Proved
-- author  : @alingalatan
-- created : 2026-12-18T20:03:14.925712+00:00
-- url     : https://prove2.me/theorems/08b6a185-905e-5b4d-8fc9-b3321de22bf7
-- title:
--   Quantum XY subdivision certificate for region 1675
-- statement:
--   Write $B$ for the following closed box in the five coordinates $(1+t,y,v,q,r)$, with integer endpoints measured in millionths.
--   $$
--   10^6 B=[1375000,1500000]\times [500000,580403]\times [250000,500000]\times [416687,1000000]\times [375020,437523].
--   $$
--   The integer subdivision predicate $\operatorname{Cover}(B)$ holds. In other words, the box admits a finite subdivision whose terminal witnesses pass the reference integer tests from §7 of [Galatan, v2](https://doi.org/10.5281/zenodo.25395811). This statement concerns the certificate itself. The real-variable soundness theorem separately interprets each accepted test.
--
--   This region is the output of join 1675 in the published subdivision.
-- source:
--   https://github.com/agalatan/grothendieck-lean/blob/2decf449377343afd36c916ceda629c9c2805a48/quantum-xy/QuantumXY/FullCover.lean#L5046-L5047

import Definitions.hex_09.hex_ef.Def_QuantumXYIntegerCheck
open QuantumXY.Refined.Cert

theorem QuantumXY.Refined.Cert.region_1675 : Cover ⟨1375000,1500000,500000,580403,250000,500000,416687,1000000,375020,437523⟩ := by sorry
