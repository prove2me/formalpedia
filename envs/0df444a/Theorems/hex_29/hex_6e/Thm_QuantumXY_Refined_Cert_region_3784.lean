-- Prove2me | Theorems.hex_29.hex_6e.Thm_QuantumXY_Refined_Cert_region_3784
-- name    : QuantumXY.Refined.Cert.region_3784
-- status  : Proved
-- author  : @alingalatan
-- created : 2026-12-18T20:07:30.453475+00:00
-- url     : https://prove2.me/theorems/296e8ed2-e7f5-55bc-8e52-7789fa048160
-- title:
--   Quantum XY subdivision certificate for region 3784
-- statement:
--   Write $B$ for the following closed box in the five coordinates $(1+t,y,v,q,r)$, with integer endpoints measured in millionths.
--   $$
--   10^6 B=[1500000,2000000]\times [500000,750000]\times [500000,750000]\times [375000,500000]\times [250000,375000].
--   $$
--   The integer subdivision predicate $\operatorname{Cover}(B)$ holds. In other words, the box admits a finite subdivision whose terminal witnesses pass the reference integer tests from §7 of [Galatan, v2](https://doi.org/10.5281/zenodo.25395811). This statement concerns the certificate itself. The real-variable soundness theorem separately interprets each accepted test.
--
--   This region is the output of join 3784 in the published subdivision.
-- source:
--   https://github.com/agalatan/grothendieck-lean/blob/2decf449377343afd36c916ceda629c9c2805a48/quantum-xy/QuantumXY/FullCover.lean#L11373-L11374

import Definitions.hex_09.hex_ef.Def_QuantumXYIntegerCheck
open QuantumXY.Refined.Cert

theorem QuantumXY.Refined.Cert.region_3784 : Cover ⟨1500000,2000000,500000,750000,500000,750000,375000,500000,250000,375000⟩ := by sorry
