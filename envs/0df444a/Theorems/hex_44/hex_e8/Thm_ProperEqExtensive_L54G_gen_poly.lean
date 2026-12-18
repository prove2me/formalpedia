-- Prove2me | Theorems.hex_44.hex_e8.Thm_ProperEqExtensive_L54G_gen_poly
-- name    : ProperEqExtensive.L54G.gen_poly
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T10:23:38.275385+00:00
-- url     : https://prove2.me/theorems/44e87af0-31ac-51ab-bb28-e9f21477cb6c
-- title:
--   The Lemma 5.4 circuit is computable in polynomial time
-- statement:
--   There is a polynomial-time computable map $A$ on bit strings such that, for every extensive-form game $\Gamma$ with encoding $\langle\Gamma\rangle$, the output $A(\langle\Gamma\rangle)$ is the encoding of the Lemma 5.4 circuit of $\Gamma$. That circuit is built with the linearised utility branch exactly when the polymatrix test passes. This is the algorithmic half of Lemma 5.4.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Lemma 5.4 and its proof, p. 14 (PDF p. 16); LP (4), p. 10 (PDF p. 12).

import Mathlib
import Definitions.hex_df.hex_a1.Def_ProperEqExtensive_L54G

namespace ProperEqExtensive.L54G

open ProperEqExtensive

theorem gen_poly : ∃ A : List Bool → List Bool, CookPvsNP.PolyTimeComputable A ∧
    ∀ Γ : EFG, A Γ.enc = encCircuit (gen Γ) := by sorry

end ProperEqExtensive.L54G
