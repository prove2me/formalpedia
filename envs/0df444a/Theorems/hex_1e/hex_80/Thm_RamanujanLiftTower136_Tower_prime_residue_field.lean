-- Prove2me | Theorems.hex_1e.hex_80.Thm_RamanujanLiftTower136_Tower_prime_residue_field
-- name    : RamanujanLiftTower136.Tower.prime_residue_field
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:11:07.170335+00:00
-- url     : https://prove2.me/theorems/1e80c44e-56df-53e5-a4ad-0abe5c2a343c
-- title:
--   (3.3): $a+b\omega\mapsto a+bs_p$ has kernel $P=(p,\omega-s_p)$, so $\mathcal O_F/P\simeq\mathbb F_p$
-- statement:
--   This formalizes equation (3.3) and the sentence following it: the prime ideal $P=P_p=(p,\omega-s_p)$ has residue field $\mathbb F_p$.
--
--   **Setting.** Let $p\equiv1\pmod{17}$ be prime, and let $s_p$ be the smallest residue in $\{0,\dots,p-1\}$ that is a root of $X^2-X-4$ modulo $p$. Put $P=(p,\omega-s_p)\subseteq\mathcal O_F$.
--
--   **Statement.**
--
--   1. $s_p<p$ and $s_p^2-s_p-4\equiv0\pmod p$, so the smaller root is well defined.
--
--   2. The map $a+b\omega\mapsto a+b\,s_p\pmod p$ is a surjective ring homomorphism $\mathcal O_F\to\mathbb F_p$ with kernel exactly $P$.
--
--   3. Consequently
--   $$\mathcal O_F/P\simeq\mathbb F_p,\qquad N(P)=p .$$
--
--   This is the residue field whose plane $\mathbb F_p^2$ has $p+1$ lines, indexing the edge labels.
--
--   **Formalization Note** `admissible`, `smallerRoot`, `P`, and `OF` are the platform definitions.
-- source:
--   Strongly explicit Ramanujan 2-lift towers via Hilbert modular forms (mission paper), Section 3.2, equation (3.3): 'Let s_p be the smaller root in {0, ..., p − 1} and define P = P_p = (p, ω − s_p), N(P) = p. Indeed, the map a + bω ↦ a + bs_p (mod p) has kernel P, so O_F/P ≃ F_p.'

import Definitions.hex_37.hex_07.Def_RamanujanLiftTower136_Tower_Ideals

namespace RamanujanLiftTower136.Tower
theorem prime_residue_field :
    ∀ p : ℕ, admissible p →
      smallerRoot p < p ∧
      ((smallerRoot p : ZMod p) ^ 2 - (smallerRoot p : ZMod p) - 4 = 0) ∧
      (∃ φ : OF →+* ZMod p, Function.Surjective φ ∧ RingHom.ker φ = P p) ∧
      Nonempty (OF ⧸ P p ≃+* ZMod p) := by sorry
end RamanujanLiftTower136.Tower
