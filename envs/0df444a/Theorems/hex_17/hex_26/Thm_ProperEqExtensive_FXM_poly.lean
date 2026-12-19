-- Prove2me | Theorems.hex_17.hex_26.Thm_ProperEqExtensive_FXM_poly
-- name    : ProperEqExtensive.FXM.poly
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T02:05:23.628706+00:00
-- url     : https://prove2.me/theorems/17264133-0260-5236-bb65-60244260b3fa
-- title:
--   FIXP$_a$ reduction: polynomial-time assembly of the augmented circuit instance
-- statement:
--   This is the purely syntactic, polynomial-time part of the circuit construction for part (1) of Theorem 5.7. It assembles the FIXP$_a$ instance from the code of a circuit produced by an arbitrary polynomial-time map $A$.
--
--   **Claim.** Let $A$ be a polynomial-time computable map on bit strings and let $k\in\mathbb N$. There is a polynomial-time computable map $P$ with the following property. Let $\Gamma$ be an extensive-form game and $\delta$ a rational, and write $L=|\langle\Gamma\rangle\langle\delta\rangle|$ for the bit length of the concatenated code. If $A(\langle\Gamma\rangle)=\langle F\rangle$ is the code of a circuit $F$ with $n_F$ inputs, then
--   $$
--   P\big(\langle\Gamma\rangle\langle\delta\rangle\big)=\big\langle n_F\big\rangle\,\big\langle \mathrm{fx}(F,\,L^k+k)\big\rangle\,\big\langle 2^{-(L+1)}\big\rangle .
--   $$
--   Here $\mathrm{fx}(F,m)$ is $F$ with the repeated-squaring gadget of $m+1$ gates appended, as in the definition `ProperEqExtensive_FXGadget`. Its outputs are the gadget's last gate followed by $F$'s outputs.
--
--   The map $P$ splits off the self-delimiting code $\langle\Gamma\rangle$ and runs $A$ on it. It then edits the circuit code: it appends $m+1=L^k+k+1$ gate codes, whose indices have $O(\log L)$ bits, and prepends one output index. Finally it writes $\langle n_F\rangle$ in front and the rational $2^{-(L+1)}$ at the end. Every step takes time polynomial in $L$. This is the formatting half of the reduction in the proof of Theorem 5.7(1). The mathematical half is that fixed points of $\mathrm{fx}(F,m)$ are $\epsilon$-sequentially proper equilibria with $\epsilon=(1/2)^{2^m}$.
--
--   **Formalization Note** The input number $n_F$ is `F.nIn`. The codes are `encNat`, `encCircuit` and `encRat` from `ProperEqExtensive_Cx`, and polynomial time is `CookPvsNP.PolyTimeComputable`.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Section 2.2 (repeated squaring, PDF p. 8), Definition 2.7 (PDF p. 8), proof of Theorem 5.7(1) (PDF p. 18).

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq
import Definitions.hex_bd.hex_e6.Def_ProperEqExtensive_FXGadget

namespace ProperEqExtensive.FXM

open ProperEqExtensive

theorem poly (A : List Bool → List Bool) (hA : CookPvsNP.PolyTimeComputable A) (k : ℕ) :
    ∃ P : List Bool → List Bool, CookPvsNP.PolyTimeComputable P ∧
      ∀ (Γ : EFG) (δ : ℚ) (F : Circuit), A Γ.enc = encCircuit F →
        P (Γ.enc ++ encRat δ) = encNat F.nIn ++
          encCircuit (FX.fxC F ((Γ.enc ++ encRat δ).length ^ k + k)) ++
            encRat (1 / 2 ^ ((Γ.enc ++ encRat δ).length + 1)) := by sorry

end ProperEqExtensive.FXM
