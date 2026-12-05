-- Prove2me | Theorems.hex_30.hex_cf.Thm_WeilConjectures_PoincareDuality_TraceFK_qfConst_trace_output
-- name    : WeilConjectures.PoincareDuality.TraceFK.qfConst_trace_output
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T20:11:26.752647+00:00
-- url     : https://prove2.me/theorems/30cfa74c-743d-5fc0-866c-90f30d89d7dc
-- title:
--   Base change of the trace of a finite model, with the output coefficient
-- statement:
--   Consider two finite models $(j,p)$ and $(j',p')$, with $j:U\to P$, $p:P\to Y$, $j':U'\to P'$, $p':P'\to Y'$ ($j,j'$ open immersions, $p,p'$ finite, $j\circ p$ and $j'\circ p'$ flat and locally of finite presentation), related by cartesian squares $U'=U\times_PP'$ (maps $u,j'$) and $P'=P\times_YY'$ (maps $i,p'$) over $v:Y'\to Y$, and an abelian group $A$. The image under $v^*$ of the trace of $(j,p)$ at $A_Y$, composed with $v^*A_Y\cong A_{Y'}$, equals the base change map in degree zero, the identification of $i^*j_!(j\circ p)^*A_Y$ with $j'_!(j'\circ p')^*v^*A_Y$, the coefficient isomorphism $v^*A_Y\cong A_{Y'}$, and the trace of $(j',p')$ at $A_{Y'}$.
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
open WeilConjectures.TraceFormula.Additivity (sqPullIso)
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

theorem WeilConjectures.PoincareDuality.TraceFK.qfConst_trace_output :
    (PB v).map ((qfTrace (openFiniteModel j p)).app (const Y A)) ≫ (constIso v A).hom =
      higherDirectImageBaseChange hP 0 ((PB (j ≫ p) ⋙ shriek j).obj (const Y A)) ≫
        (higherDirectImage p' 0).map
          ((shriekCartesianIso j i u j' hJ).hom.app ((PB (j ≫ p)).obj (const Y A)) ≫
            (shriek j').map ((sqPullIso (j ≫ p) v (j' ≫ p') u
              (hJ.paste_vert hP).w.symm).hom.app (const Y A))) ≫
        (higherDirectImage p' 0).map
          ((shriek j').map ((PB (j' ≫ p')).map (constIso v A).hom)) ≫
        (qfTrace (openFiniteModel j' p')).app (const Y' A) := by sorry
