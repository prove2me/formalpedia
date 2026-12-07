-- Prove2me | Theorems.hex_0b.hex_90.Thm_WeilConjectures_CurveTrace_Trace_closedR1PhiLambda_coh
-- name    : WeilConjectures.CurveTrace.Trace.closedR1PhiLambda_coh
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T09:57:33.801823+00:00
-- url     : https://prove2.me/theorems/0b906bb5-1bab-542d-af1f-39f0a24cbdae
-- title:
--   The closed comparison is compatible with Frobenius-type maps, $\mathbb Z/n$-modules
-- statement:
--   Let $\bar X\supseteq\bar U$ be an open immersion $\iota$, $i_b:\bar Z\to\bar X$ a closed immersion, $i_p:Z_h\to\bar U$ a closed immersion and $\iota_Z:Z_h\to\bar Z$ an open immersion forming a cartesian square (universe $0$), with isomorphisms $\sigma$, $\sigma_Z$ and the same compatibilities. For a sheaf $N$ of $\mathbb Z/n$-modules on $Z_{ét}$, the same identity holds for `closedShriekPhiΛ`.
--
--   **Formalization Note.** The statement file carries a local limit `set_option maxHeartbeats 400000`.
-- source:
--   Stacks Project, chapter The Trace Formula (chapter PDF compiled 2026-07-14), Theorem 16.1 (tag 03UG), proof, Steps 1 and 2: additivity of $\mathrm{Tr}(\pi^*_X|R\Gamma_c)$ along $0\to j_!j^{-1}K\to K\to i_*i^{-1}K\to0$ for a closed complement, and the case of dimension $0$, p. 19. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_79.hex_9f.Def_WeilConjectures_CurveTrace_TraceClosed

open WeilConjectures WeilConjectures.CurveTrace
open WeilConjectures.CurveTrace.Trace
set_option Elab.async false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale CategoryTheory.Abelian
open CoefficientComplex CoefficientComplex.Coefficients CompactFrobenius FrameClass.DerivedLocal
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (n : ℕ)
variable {Xb Ub Zb Zh Z U : Scheme.{0}} (ι : Ub ⟶ Xb) [IsOpenImmersion ι] (ib : Zb ⟶ Xb)
  [IsClosedImmersion ib] (ip : Zh ⟶ Ub) [IsClosedImmersion ip] (ιZ : Zh ⟶ Zb)
  [IsOpenImmersion ιZ] (S1 : IsPullback ip ιZ ι ib)
  (iZ : Z ⟶ U) (π : Ub ⟶ U) (πZ : Zh ⟶ Z) (H : IsPullback πZ ip iZ π)
variable (σ : Xb ⟶ Xb) [IsIso σ] (σZ : Zb ⟶ Zb) [IsIso σZ] (hσ : σZ ≫ ib = ib ≫ σ)
  (F : Ub ⟶ Ub) (FZ : Zh ⟶ Zh) (Hι : IsPullback F ι ι σ) (HιZ : IsPullback FZ ιZ ιZ σZ)
  (H' : IsPullback FZ ip ip F) (hπ : F ≫ π = π) (hπZ : FZ ≫ πZ = πZ)
include H'
set_option maxHeartbeats 400000

theorem WeilConjectures.CurveTrace.Trace.closedR1PhiLambda_coh (N : Sheaves Z n) :
    (coefficientPullback n σ).map (closedShriekPhiΛ n ι ib ip ιZ S1 iZ π πZ H N) ≫
        (bcΛ n ib σ σZ hσ).app ((nativeShriek ιZ n).obj ((coefficientPullback n πZ).obj N)) ≫
        (CoefficientFibre.coefficientPushforward n ib).map (closedShriekBetaΛ n ιZ σZ FZ HιZ πZ hπZ N) =
      closedShriekBetaΛ n ι σ F Hι π hπ ((CoefficientFibre.coefficientPushforward n iZ).obj N) ≫
        closedShriekPhiΛ n ι ib ip ιZ S1 iZ π πZ H N := by sorry
