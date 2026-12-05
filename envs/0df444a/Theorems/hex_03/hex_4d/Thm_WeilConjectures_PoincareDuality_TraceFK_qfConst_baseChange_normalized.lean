-- Prove2me | Theorems.hex_03.hex_4d.Thm_WeilConjectures_PoincareDuality_TraceFK_qfConst_baseChange_normalized
-- name    : WeilConjectures.PoincareDuality.TraceFK.qfConst_baseChange_normalized
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T20:11:17.825177+00:00
-- url     : https://prove2.me/theorems/034dc55d-9dd9-5571-9b94-f06bb2c86e11
-- title:
--   Normalized base change of the constant trace of a finite model
-- statement:
--   Consider two finite models $(j,p)$ and $(j',p')$, with $j:U\to P$, $p:P\to Y$, $j':U'\to P'$, $p':P'\to Y'$ ($j,j'$ open immersions, $p,p'$ finite, $j\circ p$ and $j'\circ p'$ flat and locally of finite presentation), related by cartesian squares $U'=U\times_PP'$ (maps $u,j'$) and $P'=P\times_YY'$ (maps $i,p'$) over $v:Y'\to Y$, and an abelian group $A$. The image under $v^*$ of the comparison $(j\circ p)^*A_Y\cong A_U$ followed by the trace of $(j,p)$, composed with $v^*A_Y\cong A_{Y'}$, equals the base change map in degree zero, followed by the identification $i^*j_!A_U\cong j'_!A_{U'}$, the comparison $(j'\circ p')^*A_{Y'}\cong A_{U'}$ and the trace of $(j',p')$.
-- source:
--   Auxiliary step, of this formalization, in the proof of “The quasi-finite trace on constants commutes with base change”, which follows Freitag–Kiehl, Etale Cohomology and the Weil Conjecture (1988), Ch. II, Lemma 1.1, p. 135 (PDF p. 151): the trace mapping f_*f^*F → F of a quasi-finite flat morphism, Σ n(β)·s_β on stalks. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_9d.hex_e8.Def_WeilConjectures_Etale_TraceFlatLocalSectionsHeavy
import Definitions.hex_6d.hex_78.Def_WeilConjectures_Etale_TraceFlatPieceHeavy2
import Definitions.hex_83.hex_32.Def_WeilConjectures_PoincareDuality_TraceFKQfTraceHeavy
import Mathlib
import Definitions.hex_42.hex_b4.Def_WeilConjectures_CurveTrace_ShriekCartesianUnit
import Definitions.hex_4f.hex_cd.Def_WeilConjectures_PoincareDuality_TraceFKQfTraceFiniteModelApp

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.PoincareDuality.TraceFK
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.CurveTrace.ParallelComponents.Pasting (shriekCartesianIso)
local notation "PB" => smallEtalePullback
set_option backward.isDefEq.respectTransparency false
variable {U P Y U' P' Y' : Scheme.{0}}
variable (j : U ⟶ P) (p : P ⟶ Y) (j' : U' ⟶ P') (p' : P' ⟶ Y')
variable [IsOpenImmersion j] [IsOpenImmersion j'] [IsFinite p] [IsFinite p']
variable {i : P' ⟶ P} {u : U' ⟶ U} {v : Y' ⟶ Y}
variable (hJ : IsPullback u j' j i) (hP : IsPullback i p' p v)
variable [Flat (j ≫ p)] [LocallyOfFinitePresentation (j ≫ p)]
variable [Flat (j' ≫ p')] [LocallyOfFinitePresentation (j' ≫ p')]
variable (A : Ab.{1})
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.PoincareDuality.TraceFK.qfConst_baseChange_normalized :
    (PB v).map ((higherDirectImage p 0).map ((shriek j).map (constIso (j ≫ p) A).inv) ≫
      (qfTrace (openFiniteModel j p)).app (const Y A)) ≫ (constIso v A).hom =
      higherDirectImageBaseChange hP 0 ((shriek j).obj (const U A)) ≫
        (higherDirectImage p' 0).map
          ((shriekCartesianIso j i u j' hJ).hom.app (const U A) ≫
            (shriek j').map (constIso u A).hom) ≫
        (higherDirectImage p' 0).map ((shriek j').map (constIso (j' ≫ p') A).inv) ≫
        (qfTrace (openFiniteModel j' p')).app (const Y' A) := by sorry
