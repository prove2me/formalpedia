-- Prove2me | Theorems.hex_01.hex_fd.Thm_NetworkEquilibriumCLS_LinearNash_phi_decode_poly
-- name    : NetworkEquilibriumCLS.LinearNash.phi_decode_poly
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T23:22:26.823798+00:00
-- url     : https://prove2.me/theorems/01fd0c4f-e82e-5b85-8d77-cd77620d20b5
-- title:
--   Polynomial-time two-way decoder of Theorem 4.5
-- statement:
--   Let $g_B$ be any polynomial-time map on the tagged pair alphabet (Cook's one-tape machines). Then there is a polynomial-time map $D$ such that for every rational quadratic $p$ in dimension $m$ and every list $z$ of rationals:
--
--   1. if `bilinearDecode m z` is a fractional block average $w$, then $D(\operatorname{enc}(p)\#\operatorname{enc}(z))=\operatorname{enc}(w)$;
--   2. if `bilinearDecode m z` is a bit vector $b$, then $D(\operatorname{enc}(p)\#\operatorname{enc}(z))=g_B(\operatorname{enc}(p)\#b)$.
--
--   This is the decoder of Theorem 4.5: it checks the control values of the bilinear KKT point and either returns $z_q$ (Lemma 4.3) or applies the Boolean local-search decoder $D_p$ of Lemma 3.2 (Lemma 4.4).
-- source:
--   Anagnostides, Panageas and Yan, The Complexity of Nash Equilibrium in Network Congestion and Coordination Games, STOC 2027 submission #653 (https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/653.pdf), proof of Theorem 4.5 (p.14)

import Mathlib
import Definitions.hex_3e.hex_d2.Def_NetworkEquilibriumCLS_LinearNash_BilinearPotential
import Definitions.hex_37.hex_c6.Def_NetworkEquilibriumCLS_LinearNash_Encoding

namespace NetworkEquilibriumCLS.LinearNash

theorem phi_decode_poly : ∀ gB : List (Option (Bool ⊕ Bool)) → List Bool, PolyTime gB →
    ∃ D : List (Option (Bool ⊕ Bool)) → List Bool, PolyTime D ∧
      ∀ (m : ℕ) (p : Quadratic m) (zs : List ℚ),
        (∀ w, bilinearDecode m zs = .inl w →
          D (pairCode (encQuadratic p) (encList encRat zs)) = encList encRat w) ∧
        (∀ b, bilinearDecode m zs = .inr b →
          D (pairCode (encQuadratic p) (encList encRat zs)) = gB (pairCode (encQuadratic p) b)) := by sorry

end NetworkEquilibriumCLS.LinearNash
