-- Prove2me | Theorems.hex_31.hex_1a.Thm_WeilConjectures_Etale_RSts_germ_relHBaseChange_diagSec
-- name    : WeilConjectures.Etale.RSts.germ_relHBaseChange_diagSec
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T20:05:48.134328+00:00
-- url     : https://prove2.me/theorems/311a0330-efc0-598b-9924-f72262903d38
-- title:
--   The germ of a base-changed class at an étale neighbourhood
-- statement:
--   Let $f:Y\to X$ be quasi-compact quasi-separated, $W\to X$ étale, $Y'=Y\times_XW$ with $f':Y'\to W$ quasi-compact, $G$ an abelian sheaf on $Y$ and $p$ a geometric point of $W$. The germ at $(W,p)$ of a class $x\in H^q(Y\times_XW,G)$ in $R^qf_*G$ equals the global germ at $p$ of the base-changed class restricted to the diagonal section.
-- source:
--   Auxiliary step, of this formalization, in the proof of “The chart trace commutes with étale base change on stalks”, which follows E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter II, §1, Lemma 1.9 and the trace $S_{X/S}=S_{\mathbb A^d_S/S}\circ S_{X/\mathbb A^d_S}$ attached to an étale chart, pp. 140–141 (PDF pp. 156–157). E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter I, Theorem 8.7 (1), p. 91 (PDF p. 107). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_a2.hex_7d.Def_WeilConjectures_Etale_HigherDirectImageBaseChange
import Definitions.hex_96.hex_93.Def_WeilConjectures_HigherDirectImage_SpConst

open WeilConjectures WeilConjectures.Etale WeilConjectures.HigherDirectImage
set_option autoImplicit false
set_option Elab.async false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open WeilConjectures.Etale WeilConjectures.HigherDirectImage.Sp
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.Etale.RSts.germ_relHBaseChange_diagSec {X Y Y' : Scheme.{0}} {f : Y ⟶ X} (W : X.Etale) {f' : Y' ⟶ W.left} {g' : Y' ⟶ Y}
    (h : IsPullback g' f' f W.hom) [QuasiCompact f] [QuasiSeparated f] (hqc : QuasiCompact f')
    (hqs : QuasiSeparated f')
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (p : Spec (.of Ω) ⟶ W.left) (q : ℕ) (G : SmallEtaleAbelianSheaf Y)
    (x : Abelian.Ext (freeSheaf (smallEtaleSiteTopology Y) ((smallEtaleBaseChange f).obj W)) G q) :
    (Scheme.pointSmallEtale p).sheafFiber.map (higherDirectImageBaseChange h q G)
      ((sheafFiberPullbackIso W.hom p).hom.app ((higherDirectImage f q).obj G)
        ((Scheme.pointSmallEtale (p ≫ W.hom)).toPresheafFiber W (Over.homMk p rfl)
          ((higherDirectImage f q).obj G).obj ((toHigherDirectImage f q G).app (op W) x))) =
    (Scheme.pointSmallEtale p).toPresheafFiber (topEtale W.left) (tP p)
      ((higherDirectImage f' q).obj ((smallEtalePullback g').obj G)).obj
      ((toHigherDirectImage f' q ((smallEtalePullback g').obj G)).app (op (topEtale W.left))
        ((relHPre f' q ((smallEtalePullback g').obj G)).map (diagSec W : topEtale W.left ⟶ _).op
          (relHBaseChange h q G W x))) := by sorry
