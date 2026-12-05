-- Prove2me | Theorems.hex_07.hex_66.Thm_WeilConjectures_PoincareDuality_TraceFK_qfConst_nativeApp_precomp_two
-- name    : WeilConjectures.PoincareDuality.TraceFK.qfConst_nativeApp_precomp_two
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T20:11:25.737553+00:00
-- url     : https://prove2.me/theorems/07669548-3c47-5052-9269-708f829c058e
-- title:
--   Reading of the constant trace under two precompositions
-- statement:
--   For a finite model $(j,p)$ — an open immersion $j:U\to P$ followed by a finite morphism $p:P\to Y$ with $j\circ p$ flat and locally of finite presentation — an abelian group $A$ and morphisms $a:X\to Z$, $b:Z\to p_*j_!A_U$, the composite $a,b$, constant trace equals $a,b$, the comparison of constant coefficients, then the trace of the model at $A_Y$.
-- source:
--   Auxiliary step, of this formalization, in the proof of “The quasi-finite trace on constants commutes with base change”, which follows Freitag–Kiehl, Etale Cohomology and the Weil Conjecture (1988), Ch. II, Lemma 1.1, p. 135 (PDF p. 151): the trace mapping f_*f^*F → F of a quasi-finite flat morphism, Σ n(β)·s_β on stalks. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_9d.hex_e8.Def_WeilConjectures_Etale_TraceFlatLocalSectionsHeavy
import Definitions.hex_6d.hex_78.Def_WeilConjectures_Etale_TraceFlatPieceHeavy2
import Definitions.hex_99.hex_b2.Def_WeilConjectures_PoincareDuality_TraceFKChartTopLevelsHeavy1
import Mathlib
import Definitions.hex_4f.hex_cd.Def_WeilConjectures_PoincareDuality_TraceFKQfTraceFiniteModelApp

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.PoincareDuality.TraceFK
open CategoryTheory AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.PoincareDuality.TraceFK.qfConst_nativeApp_precomp_two
    {U P Y : Scheme.{0}} (j : U ⟶ P) (p : P ⟶ Y)
    [IsOpenImmersion j] [IsFinite p]
    [Flat (j ≫ p)] [LocallyOfFinitePresentation (j ≫ p)] (A : Ab.{1})
    {X Z : SmallEtaleAbelianSheaf Y}
    (a : X ⟶ Z)
    (b : Z ⟶ (higherDirectImage p 0).obj ((shriek j).obj (const U A))) :
    a ≫ b ≫ (qfTraceConst (openFiniteModel j p)).app A =
      a ≫ b ≫ (higherDirectImage p 0).map ((shriek j).map (constIso (j ≫ p) A).inv) ≫
        (qfTrace (openFiniteModel j p)).app (const Y A) := by sorry
