-- Prove2me | Theorems.hex_3c.hex_0f.Thm_WeilConjectures_CurveTrace_Nonreduced_reducedTransferCoeff_HFinite
-- name    : WeilConjectures.CurveTrace.Nonreduced.reducedTransferCoeff_HFinite
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T02:33:56.185851+00:00
-- url     : https://prove2.me/theorems/3c0f4f98-aa5e-55ec-8eee-0fe0b310c079
-- title:
--   Restriction to the reduced model on compactly supported $H^2$ read through finite pushforward
-- statement:
--   Let $j:X\to Q$ be an open immersion, $p:Q\to P$ finite, $F$ a sheaf on $P$ and $z\in H^2(Q,j_!(pj)^*F)$. Under the identifications $H^2(Q,-)\cong H^2(P,p_*-)$ for the finite maps $p$ and $Q_{\mathrm{red}}\to Q\to P$ (`HFiniteEquiv`), the restriction of $z$ to the reduced model corresponds to $H^2(\rho)$ applied to $z$, where $\rho$ (`reducedTransferCoeff j p F`) is the restriction to the reduction at the level of pushed-forward sheaves.
--   For an open immersion $j:X\to Q$, $j':X_{\mathrm{red}}\to Q_{\mathrm{red}}$ is the reduced open immersion (`reducedOpenMap j`), `reductionRestrictionCoeff` the restriction $H^2(Q,j_!G)\to H^2(Q_{\mathrm{red}},j'_!G|)$ and `reducedModelCoeff` the comparison of coefficients between the models $(j,p)$ and $(j',Q_{\mathrm{red}}\to Q\to P)$.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 6.2.3, pp. 263–264. Finite pushforward is exact (Stacks, tag 03QP). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_7b.hex_c0.Def_WeilConjectures_Etale_FiniteCohomologyHeavy
import Definitions.hex_7a.hex_5b.Def_WeilConjectures_Etale_FiniteSplitResidueFieldsPolynomial
import Mathlib
import Definitions.hex_18.hex_57.Def_WeilConjectures_CurveTrace_Nonreduced_ReducedTransferCoeff

open WeilConjectures WeilConjectures.CurveTrace WeilConjectures.Etale
open WeilConjectures.CurveTrace.Nonreduced
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.Etale.TraceFlat
open WeilConjectures.PoincareDuality.TraceFK (compactH)

theorem WeilConjectures.CurveTrace.Nonreduced.reducedTransferCoeff_HFinite {X Q P : Scheme.{0}} (j : X ⟶ Q) [IsOpenImmersion j] (p : Q ⟶ P)
    [IsFinite p] (F : SmallEtaleAbelianSheaf P)
    (z : (compactH j 2).obj ((smallEtalePullback (j ≫ p)).obj F)) :
    (HFiniteEquiv (reductionInclusion Q ≫ p) _ 2).symm
        ((compactH (reducedOpenMap j) 2).map (reducedModelCoeff j p F) (reductionRestrictionCoeff j _ z)) =
      Sheaf.H.map (reducedTransferCoeff j p F) 2 ((HFiniteEquiv p _ 2).symm z) := by sorry
