-- Prove2me | Theorems.hex_3c.hex_8e.Thm_QuantumXY_Refined_Cert_region_7838
-- name    : QuantumXY.Refined.Cert.region_7838
-- status  : Proved
-- author  : @alingalatan
-- created : 2026-12-18T20:14:06.15859+00:00
-- url     : https://prove2.me/theorems/3c8e00cb-6660-5b91-9fb5-02b96bc4fb3f
-- title:
--   Quantum XY subdivision certificate for region 7838
-- statement:
--   Write $B$ for the following closed box in the five coordinates $(1+t,y,v,q,r)$, with integer endpoints measured in millionths.
--   $$
--   10^6 B=[1500000,1750000]\times [500000,750000]\times [0,1000000]\times [500000,1000000]\times [450024,1000000].
--   $$
--   The integer subdivision predicate $\operatorname{Cover}(B)$ holds. In other words, the box admits a finite subdivision whose terminal witnesses pass the reference integer tests from §7 of [Galatan, v2](https://doi.org/10.5281/zenodo.25395811). This statement concerns the certificate itself. The real-variable soundness theorem separately interprets each accepted test.
--
--   This region is the output of join 7838 in the published subdivision.
-- source:
--   https://github.com/agalatan/grothendieck-lean/blob/2decf449377343afd36c916ceda629c9c2805a48/quantum-xy/QuantumXY/FullCover.lean#L23535-L23536

import Definitions.hex_09.hex_ef.Def_QuantumXYIntegerCheck
open QuantumXY.Refined.Cert

theorem QuantumXY.Refined.Cert.region_7838 : Cover ⟨1500000,1750000,500000,750000,0,1000000,500000,1000000,450024,1000000⟩ := by sorry
