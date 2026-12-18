-- Prove2me | Theorems.hex_0a.hex_fe.Thm_CoupledMinMaxHardness_lemma_D_2
-- name    : CoupledMinMaxHardness.lemma_D_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:10:24.09148+00:00
-- url     : https://prove2.me/theorems/0afedba6-f998-5da8-89da-83f305e7136a
-- title:
--   Lemma D.2 (corrected: b : [0,1]^d → ℝ^n) — for z in the cube, γ ↦ Q^γ(z) is (√d/β̄)-Lipschitz in the Hausdorff metric on [β̄, ∞)
-- statement:
--   Let $F,A,b$ be QuasiVI data satisfying the promise of Problem 8 ($F$ $G$-Lipschitz, $A$ and $b$ $L$-Lipschitz, $Q(z)\neq\emptyset$ on the cube). For every $z\in[0,1]^d$, every $\bar\beta>0$ and all $\gamma,\gamma'\ge\bar\beta$, $d_H(Q^\gamma(z),Q^{\gamma'}(z))\le\frac{\sqrt d}{\bar\beta}|\gamma-\gamma'|$, with the Euclidean Hausdorff distance.
--
--   Differences from the source:
--   - correction: Problems 8-9: b : R^n → R^d and Q^ν(z̃) = {z : A(z̃)z ≤ b(z̃) + ν1_d} → b : [0,1]^d → R^n and ν1 with 1 ∈ R^n; reason: the printed types are inconsistent with A(z̃)z ∈ R^n; the proofs of Proposition B.2 (p. 34) and Lemma D.4 (p. 36) use b : [0,1]^d → R^n; only ill-typed data are excluded
-- source:
--   arXiv:2411.03248v3, Lemma D.2, p. 35

import Mathlib
import Definitions.hex_1b.hex_c3.Def_CoupledMinMaxHardness_Geometry
import Definitions.hex_54.hex_30.Def_CoupledMinMaxHardness_Hausdorff
import Definitions.hex_18.hex_78.Def_CoupledMinMaxHardness_QuasiVI

set_option autoImplicit false

namespace CoupledMinMaxHardness

/-- **Lemma D.2** (Bernasconi, Castiglioni, Celli and Farina, arXiv:2411.03248v3, Lemma D.2,
p. 35). "For any z ∈ [0, 1]^d and for any β̄ > 0, the correspondence γ → Q^γ(z) is
(√d/β̄)-Lipschitz in the Hausdorff metric on γ ∈ [β̄, ∞), i.e.,
d_H(Q^γ(z), Q^{γ′}(z)) ≤ √d/β̄ |γ − γ′| ∀γ, γ′ ≥ β̄."

**Formalization Note** `Q^γ(z) = {z′ ∈ [0,1]^d : A(z) z′ ≤ b(z) + γ1}` for the data of a QuasiVI
instance (Problem 8: `F` `G`-Lipschitz, `A`, `b` `L`-Lipschitz, `Q(z) ≠ ∅` on the cube). `d_H` is the
Euclidean Hausdorff distance, valued in `[0, ∞]`. -/
theorem lemma_D_2 {d n : ℕ} (P : QVIFun d n) (G L : ℝ) (hP : P.Promise G L)
    (z : Fin d → ℝ) (hz : z ∈ cube d) (βbar : ℝ) (hβ : 0 < βbar) :
    ∀ γ γ' : ℝ, βbar ≤ γ → βbar ≤ γ' →
      hausdorffDist2 (P.Q γ z) (P.Q γ' z) ≤ ENNReal.ofReal (Real.sqrt d / βbar * |γ - γ'|) := by sorry

end CoupledMinMaxHardness
