-- Prove2me | Theorems.hex_26.hex_0b.Thm_QuantumXY_Refined_Cert_region_5569
-- name    : QuantumXY.Refined.Cert.region_5569
-- status  : Proved
-- author  : @alingalatan
-- created : 2026-12-18T20:09:40.845771+00:00
-- url     : https://prove2.me/theorems/260b05b5-fb5d-5d12-9239-d15d712dca59
-- title:
--   Quantum XY subdivision certificate for region 5569
-- statement:
--   Write $B$ for the following closed box in the five coordinates $(1+t,y,v,q,r)$, with integer endpoints measured in millionths.
--   $$
--   10^6 B=[1500000,1625000]\times [500000,750000]\times [500000,750000]\times [468750,500000]\times [437500,1000000].
--   $$
--   The integer subdivision predicate $\operatorname{Cover}(B)$ holds. In other words, the box admits a finite subdivision whose terminal witnesses pass the reference integer tests from §7 of [Galatan, v2](https://doi.org/10.5281/zenodo.25395811). This statement concerns the certificate itself. The real-variable soundness theorem separately interprets each accepted test.
--
--   This region is the output of join 5569 in the published subdivision.
-- source:
--   https://github.com/agalatan/grothendieck-lean/blob/2decf449377343afd36c916ceda629c9c2805a48/quantum-xy/QuantumXY/FullCover.lean#L16728-L16729

import Definitions.hex_09.hex_ef.Def_QuantumXYIntegerCheck
open QuantumXY.Refined.Cert

theorem QuantumXY.Refined.Cert.region_5569 : Cover ⟨1500000,1625000,500000,750000,500000,750000,468750,500000,437500,1000000⟩ := by sorry
