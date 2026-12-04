-- Prove2me | Theorems.hex_10.hex_47.Thm_QubitTracking_anchor_direct_product
-- name    : QubitTracking.anchor_direct_product
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-03T16:30:33.227687+00:00
-- url     : https://prove2.me/theorems/10473afb-a37e-5b75-a55a-d3a9d86d1a9e
-- title:
--   Direct-product hardness of the anchor state — no efficient adversary with membership oracles outputs both a point of T+v and a point of S^perp+u
-- statement:
--   Let $n(\lambda)\ge\lambda$ and $n_e(\lambda)$ be polynomially bounded. Sample a secret key and the anchor state $|\Psi^{\mathsf{sk}}_{n_e,n,n}\rangle$ (Definition 4.2), and let an efficient first middle party $\mathcal A^0_M$ receive its vessel register of $2n+n_e$ qubits, with oracle access to the membership oracles $\mathcal O_{T+v}$ and $\mathcal O_{S^\perp+u}$. Suppose that $\mathcal A^0_M$ does not abort with at least inverse polynomial probability, and fix two strings $x,z$ of $2n+n_e$ of its wires. Then there is a negligible $\nu$ with
--   $$\Pr\big[x\in T+v\ \text{and}\ z\in S^\perp+u\ \big|\ \mathcal A^0_M\ \text{does not abort}\big]\le\nu(\lambda),$$
--   where $x$ and $z$ now denote the outcomes of measuring those wires in the computational basis.
--
--   This is the direct-product hardness property of coset states with membership oracles (Ben-David and Sattath; Coladangelo, Liu, Liu and Zhandry), stated for the anchor state of the paper. The paper does not state it as a numbered result; it is an auxiliary statement from which Claim 6.19 follows.
--
--   **Formalization Note** The adversary is the model `MSAdv` of the multi-stage games with $m_0=m_1=0$, assumed efficient (`MSEfficient`); only its first component $\mathcal A^0_M$ (`afterM0`) enters the statement, and its gates may query only the two membership oracles. The vessel register is handed to it on the wires `vin`; the register $\mathbf A$ of $n_e$ qubits is never touched. The two wire strings are arbitrary maps, not necessarily injective. "Inverse polynomial" is $1\le p(\lambda)\Pr[\ne\bot]$ for a polynomially bounded $p$. The function $\nu$ may depend on the adversary and on the chosen wires, and takes any nonnegative value at small $\lambda$.
-- source:
--   Bartusek, Huang, Orshansky, Yuen, How To Track Qubits Through Space and Time (Or: Sailing in a Quantum Boat), STOC 2027 submission 60 (https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/60.pdf), p. 46, auxiliary statement for the proof of Claim 6.19 (direct-product hardness of coset states; not a numbered statement of the paper).

import Definitions.hex_76.hex_1b.Def_QubitTracking_MSAdv

set_option autoImplicit false

namespace QubitTracking

open Classical in
theorem anchor_direct_product (n ne : ℕ → ℕ) (hn : PPADSIS.SubexpSIS.PolyBounded n)
    (hne : PPADSIS.SubexpSIS.PolyBounded ne) (hnl : ∀ l, l ≤ n l)
    (A : (l : ℕ) → MSAdv (ne l) (n l) 0 0)
    (hA : MSEfficient (m0 := fun _ => 0) (m1 := fun _ => 0) A .search)
    (hε' : ∃ p : ℕ → ℕ, PPADSIS.SubexpSIS.PolyBounded p ∧
      ∀ l, (1 : ℝ) ≤ (p l : ℝ) * (A l).notAbortProb .search)
    (x z : (l : ℕ) → Fin (n l + ne l + n l) → (A l).W) :
    ∃ ν : ℕ → ℝ, PPADSIS.SubexpSIS.Negligible ν ∧
      ∀ l,
        (avg fun ω : GSample (ne l) (n l) 0 0 =>
            ∑ f : Bits (Fin (ne l) ⊕ (A l).W),
              if (fun k => f (Sum.inr (x l k))) - anchorV (n l) (ne l) (n l) ω.1 ω.2.2.1 ∈
                    anchorT (n l) (ne l) ω.1 ∧
                  (fun k => f (Sum.inr (z l k))) - anchorU (n l) (ne l) (n l) ω.1 ω.2.1 ∈
                    perp (anchorS (n l) ω.1)
              then Complex.normSq ((A l).afterM0 .search ω f) else 0) /
          (A l).notAbortProb .search ≤ ν l := by sorry

end QubitTracking
