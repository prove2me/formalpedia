-- Prove2me | Theorems.hex_2a.hex_d4.Thm_ContiguousCake597_Approximate_HD_dec_impl
-- name    : ContiguousCake597.Approximate.HD.dec_impl
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T03:25:41.953475+00:00
-- url     : https://prove2.me/theorems/2ad49fce-f0f4-5f3a-a0ab-923567c94189
-- title:
--   Polynomial-time answer map
-- statement:
--   Let $F$ be any polynomial-time map. Then there is a polynomial-time map $g$ with the following property. Let $s=\mathrm{enc}(S)\,\mathrm{enc}(P)$ be a valid End-of-Line instance with $F(s)=\mathrm{enc}(C_1)\,\mathrm{enc}(C_2)$ and $C_1.n=8N$. Then for every rational vector $z$ on the vertices of the compiled threshold graph, $g(s,\mathrm{enc}(z))$ equals the first candidate endpoint, over all copies $k<3N\cdot 8^2$, whose bit string is an End-of-Line solution, and $0^n$ if there is none.
-- source:
--   Glue of the reduction End-of-Line ≤ threshold games (DFHM arXiv:2209.15149 §3.2, Theorem 4.23), cited in Kawase–Roy–Sanpui STOC 2027 #597 §3

import Definitions.hex_78.hex_ac.Def_ContiguousCake597_Approximate_HDGlue

namespace ContiguousCake597.Approximate.HD

theorem dec_impl (F : List Bool → List Bool) (hF : CookPvsNP.PolyTimeComputable F) :
    ∃ g : List (Option (Bool ⊕ Bool)) → List Bool, CookPvsNP.PolyTimeComputable g ∧
    ∀ (S P C1 C2 : ConstrSOSP.Circuit), S.WF → P.WF → S.n = P.n → 1 ≤ S.n →
      F (ConstrSOSP.encCircuit S ++ ConstrSOSP.encCircuit P) =
        ConstrSOSP.encCircuit C1 ++ ConstrSOSP.encCircuit C2 →
      C1.n = (IF S P).N * 8 →
      ∀ z : Fin (kcompile (pcNet C1 (C1.n / 8) 8)).n → ℚ,
        g (pairEnc (ConstrSOSP.encCircuit S ++ ConstrSOSP.encCircuit P)
            (CardinalMatching.encRatVec _ z)) =
          decOut S P (pcNet C1 (C1.n / 8) 8) z := by sorry

end ContiguousCake597.Approximate.HD
