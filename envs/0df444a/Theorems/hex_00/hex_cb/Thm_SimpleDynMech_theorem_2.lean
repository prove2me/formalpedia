-- Prove2me | Theorems.hex_00.hex_cb.Thm_SimpleDynMech_theorem_2
-- name    : SimpleDynMech.theorem_2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T19:58:19.311547+00:00
-- url     : https://prove2.me/theorems/00cbae56-8c6e-58d2-9f19-7db2e9849188
-- title:
--   Theorem 2 — with unlimited supply a dynamic posted-price mechanism is optimal among all anonymous mechanisms
-- statement:
--   In every multi-period market whose inventory constraint is non-binding — read as unlimited supply, encoded as $I\ge T$ (the total mass of buyers), so that no mechanism can violate it — there is a dynamic posted-price mechanism achieving the optimal revenue among all anonymous mechanisms: a feasible mechanism $M$ with $\mathrm{rev}(M')\le\mathrm{rev}(M)$ for every feasible anonymous mechanism $M'$, in which in every period $t$ the seller offers the good at a price $p_t$ (each buyer present either waits or buys at $p_t$, and his choice is a best one of the two).
--
--   Differences from the source:
--   - encoding: periods t ∈ {1,…,T}, U_{T+1} ≡ 0 → periods t ∈ {0,…,T−1} (ℕ, t < T), utility M T ≡ 0; reason: Lean index base; a shift by one, same instances
--   - encoding: finite measure μ on [0,1], F_t(v) = ∫_0^v f_t dμ, total mass 1 → finite μ on ℝ with every integral over [0,1]; the market is the data (μ, f_t ≥ 0 on [0,1], ∫_{[0,1]} f_t dμ = 1); reason: only the restriction of μ to [0,1] enters; the paper's WLOG representation (p. 9) is taken as the definition
--   - encoding: mechanisms r_t, p_t : [0,1] → [0,1] whose revenue and sold mass are integrals against μ → r_t, p_t μ-a.e. measurable on [0,1] (IsAEMeasurableMech, part of IsFeasible); reason: the integrals (rev) and the inventory constraint of (RM) presuppose measurability; a.e.-measurability is the weakest condition under which they are defined
--   - reading: optimal revenue among all anonymous mechanisms → revenue M' ≤ revenue M for every M' with IsFeasible M' (direct form satisfying (IC), (VP) and the inventory constraint of (RM)), M itself feasible; reason: revelation principle (pp. 9–10), the paper's standing convention that every mechanism satisfies (VP) (p. 10), and problem (RM) (p. 11)
--   - reading: the inventory constraint is non-binding → hypothesis (T : ℝ) ≤ I (unlimited supply); reason: abstract (p. 1) 'if supply is unlimited', p. 3 'with unbounded supply', and the proof drops the constraint and applies Lemma 4 with k = 0 (p. 17); with I ≥ T no mechanism can sell more than I, exactly as with I = ∞
--   - reading: the seller offers the good for a price p_t in period t → the direct mechanism takes one of the offered options at every v ∈ [0,1], and the option it assigns is a best one of the offered menu for that type; reason: an offered option is available to every buyer; the paper's construction (pp. 17–18) makes the assigned choice optimal (footnote 8: r*_t is an equilibrium)
-- source:
--   Correa, Cristi and Vargas Koch, The Simplicity of Optimal Dynamic Mechanisms, arXiv:2410.11738v1, Theorem 2, p. 3

import Mathlib
import Definitions.hex_fc.hex_d2.Def_SimpleDynMech_MenuShapes

namespace SimpleDynMech

/-- **Theorem 2** (Correa, Cristi and Vargas Koch, The Simplicity of Optimal Dynamic Mechanisms,
arXiv:2410.11738v1, Theorem 2, p. 3). In every multi-period market, if the inventory constraint is
non-binding, then there is a dynamic posted price mechanism achieving the optimal revenue among
all anonymous mechanisms: the seller offers the good for a price `p_t` in each period `t`.

**Formalization Note.**
* "The inventory constraint is non-binding" is read as unlimited supply (abstract, p. 1: "if
  supply is unlimited"; p. 3: "with unbounded supply"; the proof drops the constraint and applies
  Lemma 4 with `k = 0`, p. 17). It is encoded as `T ≤ I`: the total buyer mass is `T`, so with
  `I ≥ T` no mechanism can violate the inventory constraint, exactly as with `I = ∞`.
* Optimality is against every feasible anonymous mechanism (`IsFeasible`), and the optimum is
  attained. `IsPostedPriceMech M`: one price per period, every type's assigned option (wait, or
  buy at `p_t`) being a best one of the two. -/
theorem theorem_2 (m : Market) (hI : (m.T : ℝ) ≤ m.I) :
    ∃ M : Mechanism m, IsFeasible M ∧ (∀ M' : Mechanism m, IsFeasible M' → revenue M' ≤ revenue M) ∧
      IsPostedPriceMech M := by sorry

end SimpleDynMech
