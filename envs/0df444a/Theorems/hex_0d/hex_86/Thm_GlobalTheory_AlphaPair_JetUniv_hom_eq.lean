-- Prove2me | Theorems.hex_0d.hex_86.Thm_GlobalTheory_AlphaPair_JetUniv_hom_eq
-- name    : GlobalTheory.AlphaPair.JetUniv.hom_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:14:30.953944+00:00
-- url     : https://prove2.me/theorems/0d86cc35-4aa9-5f9f-bf90-0ffe4e1aca52
-- title:
--   Jet Univ: hom eq
-- statement:
--   The Jet Univ construction uses the hom eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/UniversalChartPointsOverFieldPoint.lean#L134-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/UniversalChartPointsOverFieldPoint.lean#L134-L135

import Mathlib
import Definitions.hex_ca.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_CubWeilOfInjective
import Definitions.hex_6e.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_GermEvalOneStandardPointSelf
import Definitions.hex_ae.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_UniversalChartPointsOverFieldPoint
import Theorems.hex_bf.hex_c4.Thm_GlobalTheory_ChartBaseChange_exists_pt_of_aug
import Theorems.hex_dd.hex_14.Thm_GlobalTheory_ChartBaseChange_fib_cond
import Theorems.hex_2f.hex_01.Thm_GlobalTheory_ChartBaseChange_fib_ker
import Theorems.hex_0f.hex_f0.Thm_GlobalTheory_ChartBaseChange_pt_eps_self

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS ev pt addOf)
open ReciprocityTheory.PGsh.Be2 (nEval)
open GlobalTheory.UU (CubWeil)
attribute [local instance] Over.cartesianMonoidalCategory
open Formalism.L2.FormalSeriesBounds IsLocalRing GlobalTheory.AlphaPair
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.AlphaPair GlobalTheory.AlphaPair.JetUniv
open GlobalTheory.ChartBaseChange (fib fibLift fibFst fibSnd fib_cond fib_ker exists_pt_of_aug pt_eps_self)
variable {V : Type} [CommRing V] {G : Over (Sp V)} [GrpObj G] {κ : Type}
variable {Ω : Type} [Field Ω] [Algebra V Ω] {A : Type} [CommRing A] [Algebra Ω A] [Algebra V A] [IsScalarTower V Ω A]

theorem GlobalTheory.AlphaPair.JetUniv.hom_eq : spMap (algebraMap Ω A) ≫ spMap (algebraMap V Ω) = spMap (algebraMap V A) := by sorry
