-- Prove2me | Theorems.hex_29.hex_8d.Thm_QuantumXY_Refined_Cert_region_4917
-- name    : QuantumXY.Refined.Cert.region_4917
-- status  : Proved
-- author  : @alingalatan
-- created : 2026-12-18T20:07:59.439022+00:00
-- url     : https://prove2.me/theorems/298d2b3f-b12a-5d85-bdd1-73282cd4c5cb
-- title:
--   Quantum XY subdivision certificate for region 4917
-- statement:
--   Write $B$ for the following closed box in the five coordinates $(1+t,y,v,q,r)$, with integer endpoints measured in millionths.
--   $$
--   10^6 B=[1500000,1625000]\times [500000,625000]\times [500000,625000]\times [437500,500000]\times [375000,437500].
--   $$
--   The integer subdivision predicate $\operatorname{Cover}(B)$ holds. In other words, the box admits a finite subdivision whose terminal witnesses pass the reference integer tests from §7 of [Galatan, v2](https://doi.org/10.5281/zenodo.25395811). This statement concerns the certificate itself. The real-variable soundness theorem separately interprets each accepted test.
--
--   This region is the output of join 4917 in the published subdivision.
-- source:
--   https://github.com/agalatan/grothendieck-lean/blob/2decf449377343afd36c916ceda629c9c2805a48/quantum-xy/QuantumXY/FullCover.lean#L14772-L14773

import Definitions.hex_09.hex_ef.Def_QuantumXYIntegerCheck
open QuantumXY.Refined.Cert

theorem QuantumXY.Refined.Cert.region_4917 : Cover ⟨1500000,1625000,500000,625000,500000,625000,437500,500000,375000,437500⟩ := by sorry
