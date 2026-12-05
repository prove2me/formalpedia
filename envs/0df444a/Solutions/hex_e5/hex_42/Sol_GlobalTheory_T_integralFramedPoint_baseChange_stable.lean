-- Prove2me | solution 1 for GlobalTheory.T.integralFramedPoint_baseChange_stable
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:50:29.365096+00:00
-- url     : https://prove2.me/submissions/e0ccea89-9946-4060-ac72-b4d2365894a7

import Mathlib
import Definitions.hex_d2.hex_7b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_FinExtIn
import Definitions.hex_2b.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IntegralFramedPointBaseChangeStable
import Definitions.hex_b3.hex_74.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IntegralFramedPointBaseChangeStableStatement
import Theorems.hex_2b.hex_c1.Thm_GlobalTheory_IntFrBaseChange_exists_intFr_baseChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
attribute [local instance] Over.cartesianMonoidalCategory
theorem solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l), PullbackSections.IntFrBCSt Xo c := by
  first | exact @GlobalTheory.IntFrBaseChange.exists_intFr_baseChange | exact GlobalTheory.IntFrBaseChange.exists_intFr_baseChange | (intros; apply GlobalTheory.IntFrBaseChange.exists_intFr_baseChange <;> assumption)
