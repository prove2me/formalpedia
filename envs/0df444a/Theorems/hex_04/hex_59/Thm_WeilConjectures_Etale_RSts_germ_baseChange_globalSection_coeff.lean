-- Prove2me | Theorems.hex_04.hex_59.Thm_WeilConjectures_Etale_RSts_germ_baseChange_globalSection_coeff
-- name    : WeilConjectures.Etale.RSts.germ_baseChange_globalSection_coeff
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T22:04:31.558164+00:00
-- url     : https://prove2.me/theorems/0459e14c-3065-54f7-9f7d-8920323d7434
-- title:
--   Germ at the identity of the base change of a global class
-- statement:
--   For a cartesian square $P_s=P'\times_{S'}\operatorname{Spec}\Omega$ ($\Omega$ separably closed) with maps $i_F:P_s\to P'$, $s_n:P_s\to\operatorname{Spec}\Omega$, and a global class $\xi$ of $R^qf'_*F$, the germ at the identity of the base change of $\xi$, followed by a coefficient map $c$, equals the stalk of the restricted class $i_F^*\xi$ composed with $c$.
-- source:
--   Auxiliary step, of this formalization, in the proof of “The chart trace commutes with étale base change on stalks”, which follows E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter II, §1, Lemma 1.9 and the trace $S_{X/S}=S_{\mathbb A^d_S/S}\circ S_{X/\mathbb A^d_S}$ attached to an étale chart, pp. 140–141 (PDF pp. 156–157). E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter I, Theorem 8.7 (1), p. 91 (PDF p. 107). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_a1.hex_23.Def_WeilConjectures_CompactTrace_CompactTraceGeometricFiberComparison

open WeilConjectures WeilConjectures.Etale WeilConjectures.CurveTrace WeilConjectures.HigherDirectImage
set_option autoImplicit false
set_option Elab.async false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.ProjLine
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK
open WeilConjectures.HigherDirectImage.Curve
open WeilConjectures.CompactTrace
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open WeilConjectures.Etale WeilConjectures.HigherDirectImage.Sp
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.Etale.RSts.germ_baseChange_globalSection_coeff {S' P' Ps : Scheme.{0}} {f' : P' ⟶ S'} {iF : Ps ⟶ P'} {Ω : Type} [Field Ω] [IsSepClosed Ω]
    {sn : Ps ⟶ Spec (.of Ω)} {s' : Spec (.of Ω) ⟶ S'} (h₁ : IsPullback iF sn f' s')
    [QuasiCompact f'] [QuasiSeparated f'] [QuasiCompact sn] [QuasiSeparated sn] (q : ℕ)
    (F : SmallEtaleAbelianSheaf P') {H : SmallEtaleAbelianSheaf Ps} (c : (smallEtalePullback iF).obj F ⟶ H)
    (ξ : Abelian.Ext (freeSheaf (smallEtaleSiteTopology P') (topEtale P')) F q) :
    (Scheme.pointSmallEtale (𝟙 (Spec (.of Ω)))).sheafFiber.map ((higherDirectImage sn q).map c)
      ((Scheme.pointSmallEtale (𝟙 (Spec (.of Ω)))).sheafFiber.map (higherDirectImageBaseChange h₁ q F)
        ((stalkToPulledStalkIso s').hom.app ((higherDirectImage f' q).obj F)
          ((Scheme.pointSmallEtale s').toPresheafFiber (topEtale S') (tP s') ((higherDirectImage f' q).obj F).obj
            (WeilConjectures.PoincareDuality.TraceFK.higherGlobalSection f' q ξ)))) =
    cohomologyToStalk sn q H (WeilConjectures.P1Proper.ElemFib.extTopEquiv H q
      ((GabberAffine.res iF F q ξ).comp (Abelian.Ext.mk₀ c) (add_zero q))) := by sorry
