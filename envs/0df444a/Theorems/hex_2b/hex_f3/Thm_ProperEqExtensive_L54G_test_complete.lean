-- Prove2me | Theorems.hex_2b.hex_f3.Thm_ProperEqExtensive_L54G_test_complete
-- name    : ProperEqExtensive.L54G.test_complete
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T10:23:38.442477+00:00
-- url     : https://prove2.me/theorems/2bf3f991-6c26-5a57-a57c-50b14c5ad59b
-- title:
--   The polymatrix test is complete: polymatrix games pass it
-- statement:
--   Let $\Gamma$ be a polymatrix extensive-form game, meaning that on the product of the sequence-form polytopes each utility is $u_i(x)=\sum_{j\ne i}x_i^\top A_{ij}x_j$. Then the exact polymatrix test passes:
--   $$\sum_{\vec\rho}D_i(c_{\vec\rho})^2=0\quad\text{for every player } i,$$
--   where $D_i(x)=u_i(x)-\langle\tilde u_i(x),x_i\rangle$ and $c_{\vec\rho}$ ranges over profiles of canonical pure strategies.
--
--   Together with soundness, this means the Lemma 5.4 circuit is piecewise linear in $x$ for every polymatrix game, as the lemma requires. The test decides polymatrix-ness exactly and deterministically.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Lemma 5.4 and its proof, p. 14 (PDF p. 16); LP (4), p. 10 (PDF p. 12).

import Mathlib
import Definitions.hex_df.hex_a1.Def_ProperEqExtensive_L54G

namespace ProperEqExtensive.L54G

open ProperEqExtensive

theorem test_complete (Γ : EFG) (h : Γ.IsPolymatrix) : polyTest Γ = true := by sorry

end ProperEqExtensive.L54G
