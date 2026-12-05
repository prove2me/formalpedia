-- Prove2me | Theorems.hex_01.hex_f5.Thm_WeilConjectures_TraceFormula_Finiteness_subsingleton_stalk_shriek
-- name    : WeilConjectures.TraceFormula.Finiteness.subsingleton_stalk_shriek
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T18:00:35.36299+00:00
-- url     : https://prove2.me/theorems/01f5102e-c5f9-50fd-9a7b-35a2c3ec70b7
-- title:
--   High direct images of an extension by zero on the projective line vanish
-- statement:
--   Let $K$ be perfect, $A$ a finitely generated $K$-algebra, $i_0:D_0\to\mathbb P^1_A$ a closed immersion finite over $A$ and $L$ finite locally constant on the complement, killed by $n$ invertible in $A$. For every separably closed geometric point $s$ of $\operatorname{Spec}A$ and every $q$, the stalk of $R^{q+3}\pi_*(j_!L)$ at $s$ is zero.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_0e.hex_e5.Def_FiniteFields_Etale_FiniteLocalSystems
import Definitions.hex_96.hex_0c.Def_WeilConjectures_Etale_Excision
import Definitions.hex_bb.hex_12.Def_WeilConjectures_Etale_HigherDirectImageComplement
import Definitions.hex_7f.hex_82.Def_WeilConjectures_ProjectiveLine

open WeilConjectures
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.ProjLine
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
variable (K : Type) [Field K] [PerfectField K] {A : Type} [CommRing A] [Algebra K A]
  [Algebra.FiniteType K A] {D0 : Scheme.{0}} (i0 : D0 ⟶ P1 A) [IsClosedImmersion i0]
  [IsFinite (i0 ≫ P1.π A)]
  (L : SmallEtaleAbelianSheaf (openCompl i0).toScheme) (hL : IsFiniteLocallyConstant L)
  (n : ℕ) (hn : IsUnit (n : A)) (hnL : n • 𝟙 L = 0)
include K hL hn hnL

theorem WeilConjectures.TraceFormula.Finiteness.subsingleton_stalk_shriek {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (s : Spec (.of Ω) ⟶ Spec (.of A)) (q : ℕ) :
    Subsingleton (ToType ((Scheme.pointSmallEtale s).sheafFiber.obj
      ((higherDirectImage (P1.π A) (q + 3)).obj ((shriek (jCompl i0)).obj L)))) := by sorry
