-- Prove2me | Theorems.hex_21.hex_79.Thm_WeilConjectures_CurveTrace_Nonreduced_reductionRestriction_transferCoeff
-- name    : WeilConjectures.CurveTrace.Nonreduced.reductionRestriction_transferCoeff
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T02:30:03.388461+00:00
-- url     : https://prove2.me/theorems/2179e87c-47df-5a43-990d-e2b983a10076
-- title:
--   Restriction to the reduction commutes with the transfer coefficients
-- statement:
--   Let $k$ be algebraically closed, $u:X\to Y$, $j_Y:Y\to P$ open, $j:X\to Q$ open, $p:Q\to P$ with $pj=j_Yu$ (and its reduced analogue), $c:P\to\operatorname{Spec}k$, $n\ge1$ invertible. For $z\in H^2(Q,j_!(pj)^*j_{Y!}\mu_n)$, the restriction to the reduction of $\kappa z$ equals $\kappa_{\mathrm{red}}$ applied to the reduced-model comparison of the restriction of $z$.
--   For an open immersion $j:X\to Q$, $j':X_{\mathrm{red}}\to Q_{\mathrm{red}}$ is the reduced open immersion (`reducedOpenMap j`), `reductionRestrictionCoeff` the restriction $H^2(Q,j_!G)\to H^2(Q_{\mathrm{red}},j'_!G|)$ and `reducedModelCoeff` the comparison of coefficients between the models $(j,p)$ and $(j',Q_{\mathrm{red}}\to Q\to P)$.
--   `transferCoeff u jY j p h n` is the coefficient map $(pj)^*j_{Y!}\mu_{Y,n}\to\mu_{X,n}$ of the transfer, for $pj=j_Yu$.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVIII, 1.1.3, p. 306; SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. IX, Corollary 4.7, p. 24. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_bb.hex_a2.Def_WeilConjectures_CurveTrace_Nonreduced_CompactTransfer

open WeilConjectures WeilConjectures.CurveTrace
open WeilConjectures.CurveTrace.Nonreduced
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.PoincareDuality.TraceFK (compactH)

theorem WeilConjectures.CurveTrace.Nonreduced.reductionRestriction_transferCoeff {k : Type} [Field k] [IsAlgClosed k] {X Y Q P : Scheme.{0}}
    (u : X ⟶ Y) (jY : Y ⟶ P) [IsOpenImmersion jY] (j : X ⟶ Q) [IsOpenImmersion j] (p : Q ⟶ P)
    (h : j ≫ p = u ≫ jY) (hR : reducedOpenMap j ≫ reductionInclusion Q ≫ p = (reducedSourceMap j ≫ u) ≫ jY)
    (c : P ⟶ Spec (.of k)) (n : ℕ) [NeZero n] (hn : (n : k) ≠ 0)
    (z : (compactH j 2).obj ((smallEtalePullback (j ≫ p)).obj ((shriek jY).obj (mu Y n)))) :
    reductionRestriction j n ((compactH j 2).map (transferCoeff u jY j p h n) z) =
      (compactH (reducedOpenMap j) 2).map
        (transferCoeff (reducedSourceMap j ≫ u) jY (reducedOpenMap j) (reductionInclusion Q ≫ p) hR n)
        ((compactH (reducedOpenMap j) 2).map (reducedModelCoeff j p ((shriek jY).obj (mu Y n)))
          (reductionRestrictionCoeff j _ z)) := by sorry
