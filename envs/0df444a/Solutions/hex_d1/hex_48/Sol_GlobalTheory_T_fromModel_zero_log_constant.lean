-- Prove2me | solution 1 for GlobalTheory.T.fromModel_zero_log_constant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T03:11:01.385157+00:00
-- url     : https://prove2.me/submissions/88281fde-d988-43e9-aab1-65332b13a023

import Mathlib
import Definitions.hex_c9.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FromModelZeroLogConstant
import Definitions.hex_41.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFlagFrame
import Definitions.hex_4f.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FromModelZeroLogConstantStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bf.hex_1d.Thm_GlobalTheory_LineNorm_fromModel_const


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.LocM GlobalTheory.TrueGeo GlobalTheory.Cartier GlobalTheory.ProjVar
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory.LineNorm MonObj
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (Y : Var F) (a : F) (n : ℕ), a ≠ 0 → n ≠ 0 → FromModel Y 0 (fun _ => 1) (fun _ e _ => Real.log (e.w (algebraMap F (AlgebraicClosure F) a)) / n) := by
  first | exact @GlobalTheory.LineNorm.fromModel_const | exact GlobalTheory.LineNorm.fromModel_const | (intros; apply GlobalTheory.LineNorm.fromModel_const <;> assumption)
end _root_.GlobalTheory.T
