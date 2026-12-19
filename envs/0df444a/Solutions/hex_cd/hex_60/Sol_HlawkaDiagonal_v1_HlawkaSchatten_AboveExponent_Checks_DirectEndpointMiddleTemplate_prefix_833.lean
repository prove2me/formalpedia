-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate.prefix_833
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-15T11:44:30.981063+00:00
-- url     : https://prove2.me/submissions/58cd9db4-dbe5-4804-860a-6675ce99badf

import Definitions.hex_23.hex_6d.Def_HlawkaDiagonal_v1_Bounds
import Definitions.hex_9f.hex_bb.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_ArithmeticGraph
import Definitions.hex_13.hex_d3.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_DirectCoefficientTemplateV2
import Definitions.hex_e7.hex_f4.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_DirectEndpointMiddleTemplate
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Ring.Parity
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.GetD
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sign.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Sign
import Mathlib.Topology.Order.Compact
import Theorems.hex_6a.hex_20.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_DirectCoefficientTemplate_eval_skeleton
import Theorems.hex_73.hex_5f.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_DirectEndpointMiddleTemplate_prefix_813
import Theorems.hex_af.hex_90.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_SourceTemplate_source_evalGraph_append

set_option autoImplicit false
open scoped BigOperators Topology ContDiff
namespace HlawkaDiagonal_v1.HlawkaSchatten
end HlawkaDiagonal_v1.HlawkaSchatten
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Calculus
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Calculus
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph.Indexed
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph.Indexed
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointFinal
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointFinal
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointFinal.Cell541V2
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointFinal.Cell541V2
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointSourceNormalized541
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointSourceNormalized541
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ExtraGraphGuards
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ExtraGraphGuards
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.GraphPrefixSemantics
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.GraphPrefixSemantics
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.GraphWitnessErasure
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.GraphWitnessErasure
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.HalfPowerTrace
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.HalfPowerTrace
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialEnclosures
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialEnclosures
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.NormalizedModelFrame
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.NormalizedModelFrame
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalInterval
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalInterval
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalPower
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalPower
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.SemanticAuxiliary
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.SemanticAuxiliary
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.SourceTemplate
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.SourceTemplate
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.VaryingPowerTrace
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.VaryingPowerTrace
namespace HlawkaDiagonal_v1.HlawkaSchatten.BelowExponent.Vertex
end HlawkaDiagonal_v1.HlawkaSchatten.BelowExponent.Vertex
namespace HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
end HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_814 (B : Fin 1080 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ Dq).take 814) = some (DirectCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu ++ [(v754 B thetaQ Dq p tau mu), (v755 B thetaQ Dq p tau mu), (v756 B thetaQ Dq p tau mu), (v757 B thetaQ Dq p tau mu), (v758 B thetaQ Dq p tau mu), (v759 B thetaQ Dq p tau mu), (v760 B thetaQ Dq p tau mu), (v761 B thetaQ Dq p tau mu), (v762 B thetaQ Dq p tau mu), (v763 B thetaQ Dq p tau mu), (v764 B thetaQ Dq p tau mu), (v765 B thetaQ Dq p tau mu), (v766 B thetaQ Dq p tau mu), (v767 B thetaQ Dq p tau mu), (v768 B thetaQ Dq p tau mu), (v769 B thetaQ Dq p tau mu), (v770 B thetaQ Dq p tau mu), (v771 B thetaQ Dq p tau mu), (v772 B thetaQ Dq p tau mu), (v773 B thetaQ Dq p tau mu), (v774 B thetaQ Dq p tau mu), (v775 B thetaQ Dq p tau mu), (v776 B thetaQ Dq p tau mu), (v777 B thetaQ Dq p tau mu), (v778 B thetaQ Dq p tau mu), (v779 B thetaQ Dq p tau mu), (v780 B thetaQ Dq p tau mu), (v781 B thetaQ Dq p tau mu), (v782 B thetaQ Dq p tau mu), (v783 B thetaQ Dq p tau mu), (v784 B thetaQ Dq p tau mu), (v785 B thetaQ Dq p tau mu), (v786 B thetaQ Dq p tau mu), (v787 B thetaQ Dq p tau mu), (v788 B thetaQ Dq p tau mu), (v789 B thetaQ Dq p tau mu), (v790 B thetaQ Dq p tau mu), (v791 B thetaQ Dq p tau mu), (v792 B thetaQ Dq p tau mu), (v793 B thetaQ Dq p tau mu), (v794 B thetaQ Dq p tau mu), (v795 B thetaQ Dq p tau mu), (v796 B thetaQ Dq p tau mu), (v797 B thetaQ Dq p tau mu), (v798 B thetaQ Dq p tau mu), (v799 B thetaQ Dq p tau mu), (v800 B thetaQ Dq p tau mu), (v801 B thetaQ Dq p tau mu), (v802 B thetaQ Dq p tau mu), (v803 B thetaQ Dq p tau mu), (v804 B thetaQ Dq p tau mu), (v805 B thetaQ Dq p tau mu), (v806 B thetaQ Dq p tau mu), (v807 B thetaQ Dq p tau mu), (v808 B thetaQ Dq p tau mu), (v809 B thetaQ Dq p tau mu), (v810 B thetaQ Dq p tau mu), (v811 B thetaQ Dq p tau mu), (v812 B thetaQ Dq p tau mu), (v813 B thetaQ Dq p tau mu)]) := by
  have hs : (skeleton B thetaQ Dq).take 814 = (skeleton B thetaQ Dq).take 813 ++
      [(skeleton B thetaQ Dq).getD 813 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_813 B thetaQ Dq p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_815 (B : Fin 1080 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ Dq).take 815) = some (DirectCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu ++ [(v754 B thetaQ Dq p tau mu), (v755 B thetaQ Dq p tau mu), (v756 B thetaQ Dq p tau mu), (v757 B thetaQ Dq p tau mu), (v758 B thetaQ Dq p tau mu), (v759 B thetaQ Dq p tau mu), (v760 B thetaQ Dq p tau mu), (v761 B thetaQ Dq p tau mu), (v762 B thetaQ Dq p tau mu), (v763 B thetaQ Dq p tau mu), (v764 B thetaQ Dq p tau mu), (v765 B thetaQ Dq p tau mu), (v766 B thetaQ Dq p tau mu), (v767 B thetaQ Dq p tau mu), (v768 B thetaQ Dq p tau mu), (v769 B thetaQ Dq p tau mu), (v770 B thetaQ Dq p tau mu), (v771 B thetaQ Dq p tau mu), (v772 B thetaQ Dq p tau mu), (v773 B thetaQ Dq p tau mu), (v774 B thetaQ Dq p tau mu), (v775 B thetaQ Dq p tau mu), (v776 B thetaQ Dq p tau mu), (v777 B thetaQ Dq p tau mu), (v778 B thetaQ Dq p tau mu), (v779 B thetaQ Dq p tau mu), (v780 B thetaQ Dq p tau mu), (v781 B thetaQ Dq p tau mu), (v782 B thetaQ Dq p tau mu), (v783 B thetaQ Dq p tau mu), (v784 B thetaQ Dq p tau mu), (v785 B thetaQ Dq p tau mu), (v786 B thetaQ Dq p tau mu), (v787 B thetaQ Dq p tau mu), (v788 B thetaQ Dq p tau mu), (v789 B thetaQ Dq p tau mu), (v790 B thetaQ Dq p tau mu), (v791 B thetaQ Dq p tau mu), (v792 B thetaQ Dq p tau mu), (v793 B thetaQ Dq p tau mu), (v794 B thetaQ Dq p tau mu), (v795 B thetaQ Dq p tau mu), (v796 B thetaQ Dq p tau mu), (v797 B thetaQ Dq p tau mu), (v798 B thetaQ Dq p tau mu), (v799 B thetaQ Dq p tau mu), (v800 B thetaQ Dq p tau mu), (v801 B thetaQ Dq p tau mu), (v802 B thetaQ Dq p tau mu), (v803 B thetaQ Dq p tau mu), (v804 B thetaQ Dq p tau mu), (v805 B thetaQ Dq p tau mu), (v806 B thetaQ Dq p tau mu), (v807 B thetaQ Dq p tau mu), (v808 B thetaQ Dq p tau mu), (v809 B thetaQ Dq p tau mu), (v810 B thetaQ Dq p tau mu), (v811 B thetaQ Dq p tau mu), (v812 B thetaQ Dq p tau mu), (v813 B thetaQ Dq p tau mu), (v814 B thetaQ Dq p tau mu)]) := by
  have hs : (skeleton B thetaQ Dq).take 815 = (skeleton B thetaQ Dq).take 814 ++
      [(skeleton B thetaQ Dq).getD 814 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_814 B thetaQ Dq p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_816 (B : Fin 1080 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ Dq).take 816) = some (DirectCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu ++ [(v754 B thetaQ Dq p tau mu), (v755 B thetaQ Dq p tau mu), (v756 B thetaQ Dq p tau mu), (v757 B thetaQ Dq p tau mu), (v758 B thetaQ Dq p tau mu), (v759 B thetaQ Dq p tau mu), (v760 B thetaQ Dq p tau mu), (v761 B thetaQ Dq p tau mu), (v762 B thetaQ Dq p tau mu), (v763 B thetaQ Dq p tau mu), (v764 B thetaQ Dq p tau mu), (v765 B thetaQ Dq p tau mu), (v766 B thetaQ Dq p tau mu), (v767 B thetaQ Dq p tau mu), (v768 B thetaQ Dq p tau mu), (v769 B thetaQ Dq p tau mu), (v770 B thetaQ Dq p tau mu), (v771 B thetaQ Dq p tau mu), (v772 B thetaQ Dq p tau mu), (v773 B thetaQ Dq p tau mu), (v774 B thetaQ Dq p tau mu), (v775 B thetaQ Dq p tau mu), (v776 B thetaQ Dq p tau mu), (v777 B thetaQ Dq p tau mu), (v778 B thetaQ Dq p tau mu), (v779 B thetaQ Dq p tau mu), (v780 B thetaQ Dq p tau mu), (v781 B thetaQ Dq p tau mu), (v782 B thetaQ Dq p tau mu), (v783 B thetaQ Dq p tau mu), (v784 B thetaQ Dq p tau mu), (v785 B thetaQ Dq p tau mu), (v786 B thetaQ Dq p tau mu), (v787 B thetaQ Dq p tau mu), (v788 B thetaQ Dq p tau mu), (v789 B thetaQ Dq p tau mu), (v790 B thetaQ Dq p tau mu), (v791 B thetaQ Dq p tau mu), (v792 B thetaQ Dq p tau mu), (v793 B thetaQ Dq p tau mu), (v794 B thetaQ Dq p tau mu), (v795 B thetaQ Dq p tau mu), (v796 B thetaQ Dq p tau mu), (v797 B thetaQ Dq p tau mu), (v798 B thetaQ Dq p tau mu), (v799 B thetaQ Dq p tau mu), (v800 B thetaQ Dq p tau mu), (v801 B thetaQ Dq p tau mu), (v802 B thetaQ Dq p tau mu), (v803 B thetaQ Dq p tau mu), (v804 B thetaQ Dq p tau mu), (v805 B thetaQ Dq p tau mu), (v806 B thetaQ Dq p tau mu), (v807 B thetaQ Dq p tau mu), (v808 B thetaQ Dq p tau mu), (v809 B thetaQ Dq p tau mu), (v810 B thetaQ Dq p tau mu), (v811 B thetaQ Dq p tau mu), (v812 B thetaQ Dq p tau mu), (v813 B thetaQ Dq p tau mu), (v814 B thetaQ Dq p tau mu), (v815 B thetaQ Dq p tau mu)]) := by
  have hs : (skeleton B thetaQ Dq).take 816 = (skeleton B thetaQ Dq).take 815 ++
      [(skeleton B thetaQ Dq).getD 815 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_815 B thetaQ Dq p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_817 (B : Fin 1080 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ Dq).take 817) = some (DirectCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu ++ [(v754 B thetaQ Dq p tau mu), (v755 B thetaQ Dq p tau mu), (v756 B thetaQ Dq p tau mu), (v757 B thetaQ Dq p tau mu), (v758 B thetaQ Dq p tau mu), (v759 B thetaQ Dq p tau mu), (v760 B thetaQ Dq p tau mu), (v761 B thetaQ Dq p tau mu), (v762 B thetaQ Dq p tau mu), (v763 B thetaQ Dq p tau mu), (v764 B thetaQ Dq p tau mu), (v765 B thetaQ Dq p tau mu), (v766 B thetaQ Dq p tau mu), (v767 B thetaQ Dq p tau mu), (v768 B thetaQ Dq p tau mu), (v769 B thetaQ Dq p tau mu), (v770 B thetaQ Dq p tau mu), (v771 B thetaQ Dq p tau mu), (v772 B thetaQ Dq p tau mu), (v773 B thetaQ Dq p tau mu), (v774 B thetaQ Dq p tau mu), (v775 B thetaQ Dq p tau mu), (v776 B thetaQ Dq p tau mu), (v777 B thetaQ Dq p tau mu), (v778 B thetaQ Dq p tau mu), (v779 B thetaQ Dq p tau mu), (v780 B thetaQ Dq p tau mu), (v781 B thetaQ Dq p tau mu), (v782 B thetaQ Dq p tau mu), (v783 B thetaQ Dq p tau mu), (v784 B thetaQ Dq p tau mu), (v785 B thetaQ Dq p tau mu), (v786 B thetaQ Dq p tau mu), (v787 B thetaQ Dq p tau mu), (v788 B thetaQ Dq p tau mu), (v789 B thetaQ Dq p tau mu), (v790 B thetaQ Dq p tau mu), (v791 B thetaQ Dq p tau mu), (v792 B thetaQ Dq p tau mu), (v793 B thetaQ Dq p tau mu), (v794 B thetaQ Dq p tau mu), (v795 B thetaQ Dq p tau mu), (v796 B thetaQ Dq p tau mu), (v797 B thetaQ Dq p tau mu), (v798 B thetaQ Dq p tau mu), (v799 B thetaQ Dq p tau mu), (v800 B thetaQ Dq p tau mu), (v801 B thetaQ Dq p tau mu), (v802 B thetaQ Dq p tau mu), (v803 B thetaQ Dq p tau mu), (v804 B thetaQ Dq p tau mu), (v805 B thetaQ Dq p tau mu), (v806 B thetaQ Dq p tau mu), (v807 B thetaQ Dq p tau mu), (v808 B thetaQ Dq p tau mu), (v809 B thetaQ Dq p tau mu), (v810 B thetaQ Dq p tau mu), (v811 B thetaQ Dq p tau mu), (v812 B thetaQ Dq p tau mu), (v813 B thetaQ Dq p tau mu), (v814 B thetaQ Dq p tau mu), (v815 B thetaQ Dq p tau mu), (v816 B thetaQ Dq p tau mu)]) := by
  have hs : (skeleton B thetaQ Dq).take 817 = (skeleton B thetaQ Dq).take 816 ++
      [(skeleton B thetaQ Dq).getD 816 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_816 B thetaQ Dq p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_818 (B : Fin 1080 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ Dq).take 818) = some (DirectCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu ++ [(v754 B thetaQ Dq p tau mu), (v755 B thetaQ Dq p tau mu), (v756 B thetaQ Dq p tau mu), (v757 B thetaQ Dq p tau mu), (v758 B thetaQ Dq p tau mu), (v759 B thetaQ Dq p tau mu), (v760 B thetaQ Dq p tau mu), (v761 B thetaQ Dq p tau mu), (v762 B thetaQ Dq p tau mu), (v763 B thetaQ Dq p tau mu), (v764 B thetaQ Dq p tau mu), (v765 B thetaQ Dq p tau mu), (v766 B thetaQ Dq p tau mu), (v767 B thetaQ Dq p tau mu), (v768 B thetaQ Dq p tau mu), (v769 B thetaQ Dq p tau mu), (v770 B thetaQ Dq p tau mu), (v771 B thetaQ Dq p tau mu), (v772 B thetaQ Dq p tau mu), (v773 B thetaQ Dq p tau mu), (v774 B thetaQ Dq p tau mu), (v775 B thetaQ Dq p tau mu), (v776 B thetaQ Dq p tau mu), (v777 B thetaQ Dq p tau mu), (v778 B thetaQ Dq p tau mu), (v779 B thetaQ Dq p tau mu), (v780 B thetaQ Dq p tau mu), (v781 B thetaQ Dq p tau mu), (v782 B thetaQ Dq p tau mu), (v783 B thetaQ Dq p tau mu), (v784 B thetaQ Dq p tau mu), (v785 B thetaQ Dq p tau mu), (v786 B thetaQ Dq p tau mu), (v787 B thetaQ Dq p tau mu), (v788 B thetaQ Dq p tau mu), (v789 B thetaQ Dq p tau mu), (v790 B thetaQ Dq p tau mu), (v791 B thetaQ Dq p tau mu), (v792 B thetaQ Dq p tau mu), (v793 B thetaQ Dq p tau mu), (v794 B thetaQ Dq p tau mu), (v795 B thetaQ Dq p tau mu), (v796 B thetaQ Dq p tau mu), (v797 B thetaQ Dq p tau mu), (v798 B thetaQ Dq p tau mu), (v799 B thetaQ Dq p tau mu), (v800 B thetaQ Dq p tau mu), (v801 B thetaQ Dq p tau mu), (v802 B thetaQ Dq p tau mu), (v803 B thetaQ Dq p tau mu), (v804 B thetaQ Dq p tau mu), (v805 B thetaQ Dq p tau mu), (v806 B thetaQ Dq p tau mu), (v807 B thetaQ Dq p tau mu), (v808 B thetaQ Dq p tau mu), (v809 B thetaQ Dq p tau mu), (v810 B thetaQ Dq p tau mu), (v811 B thetaQ Dq p tau mu), (v812 B thetaQ Dq p tau mu), (v813 B thetaQ Dq p tau mu), (v814 B thetaQ Dq p tau mu), (v815 B thetaQ Dq p tau mu), (v816 B thetaQ Dq p tau mu), (v817 B thetaQ Dq p tau mu)]) := by
  have hs : (skeleton B thetaQ Dq).take 818 = (skeleton B thetaQ Dq).take 817 ++
      [(skeleton B thetaQ Dq).getD 817 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_817 B thetaQ Dq p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_819 (B : Fin 1080 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ Dq).take 819) = some (DirectCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu ++ [(v754 B thetaQ Dq p tau mu), (v755 B thetaQ Dq p tau mu), (v756 B thetaQ Dq p tau mu), (v757 B thetaQ Dq p tau mu), (v758 B thetaQ Dq p tau mu), (v759 B thetaQ Dq p tau mu), (v760 B thetaQ Dq p tau mu), (v761 B thetaQ Dq p tau mu), (v762 B thetaQ Dq p tau mu), (v763 B thetaQ Dq p tau mu), (v764 B thetaQ Dq p tau mu), (v765 B thetaQ Dq p tau mu), (v766 B thetaQ Dq p tau mu), (v767 B thetaQ Dq p tau mu), (v768 B thetaQ Dq p tau mu), (v769 B thetaQ Dq p tau mu), (v770 B thetaQ Dq p tau mu), (v771 B thetaQ Dq p tau mu), (v772 B thetaQ Dq p tau mu), (v773 B thetaQ Dq p tau mu), (v774 B thetaQ Dq p tau mu), (v775 B thetaQ Dq p tau mu), (v776 B thetaQ Dq p tau mu), (v777 B thetaQ Dq p tau mu), (v778 B thetaQ Dq p tau mu), (v779 B thetaQ Dq p tau mu), (v780 B thetaQ Dq p tau mu), (v781 B thetaQ Dq p tau mu), (v782 B thetaQ Dq p tau mu), (v783 B thetaQ Dq p tau mu), (v784 B thetaQ Dq p tau mu), (v785 B thetaQ Dq p tau mu), (v786 B thetaQ Dq p tau mu), (v787 B thetaQ Dq p tau mu), (v788 B thetaQ Dq p tau mu), (v789 B thetaQ Dq p tau mu), (v790 B thetaQ Dq p tau mu), (v791 B thetaQ Dq p tau mu), (v792 B thetaQ Dq p tau mu), (v793 B thetaQ Dq p tau mu), (v794 B thetaQ Dq p tau mu), (v795 B thetaQ Dq p tau mu), (v796 B thetaQ Dq p tau mu), (v797 B thetaQ Dq p tau mu), (v798 B thetaQ Dq p tau mu), (v799 B thetaQ Dq p tau mu), (v800 B thetaQ Dq p tau mu), (v801 B thetaQ Dq p tau mu), (v802 B thetaQ Dq p tau mu), (v803 B thetaQ Dq p tau mu), (v804 B thetaQ Dq p tau mu), (v805 B thetaQ Dq p tau mu), (v806 B thetaQ Dq p tau mu), (v807 B thetaQ Dq p tau mu), (v808 B thetaQ Dq p tau mu), (v809 B thetaQ Dq p tau mu), (v810 B thetaQ Dq p tau mu), (v811 B thetaQ Dq p tau mu), (v812 B thetaQ Dq p tau mu), (v813 B thetaQ Dq p tau mu), (v814 B thetaQ Dq p tau mu), (v815 B thetaQ Dq p tau mu), (v816 B thetaQ Dq p tau mu), (v817 B thetaQ Dq p tau mu), (v818 B thetaQ Dq p tau mu)]) := by
  have hs : (skeleton B thetaQ Dq).take 819 = (skeleton B thetaQ Dq).take 818 ++
      [(skeleton B thetaQ Dq).getD 818 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_818 B thetaQ Dq p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_820 (B : Fin 1080 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ Dq).take 820) = some (DirectCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu ++ [(v754 B thetaQ Dq p tau mu), (v755 B thetaQ Dq p tau mu), (v756 B thetaQ Dq p tau mu), (v757 B thetaQ Dq p tau mu), (v758 B thetaQ Dq p tau mu), (v759 B thetaQ Dq p tau mu), (v760 B thetaQ Dq p tau mu), (v761 B thetaQ Dq p tau mu), (v762 B thetaQ Dq p tau mu), (v763 B thetaQ Dq p tau mu), (v764 B thetaQ Dq p tau mu), (v765 B thetaQ Dq p tau mu), (v766 B thetaQ Dq p tau mu), (v767 B thetaQ Dq p tau mu), (v768 B thetaQ Dq p tau mu), (v769 B thetaQ Dq p tau mu), (v770 B thetaQ Dq p tau mu), (v771 B thetaQ Dq p tau mu), (v772 B thetaQ Dq p tau mu), (v773 B thetaQ Dq p tau mu), (v774 B thetaQ Dq p tau mu), (v775 B thetaQ Dq p tau mu), (v776 B thetaQ Dq p tau mu), (v777 B thetaQ Dq p tau mu), (v778 B thetaQ Dq p tau mu), (v779 B thetaQ Dq p tau mu), (v780 B thetaQ Dq p tau mu), (v781 B thetaQ Dq p tau mu), (v782 B thetaQ Dq p tau mu), (v783 B thetaQ Dq p tau mu), (v784 B thetaQ Dq p tau mu), (v785 B thetaQ Dq p tau mu), (v786 B thetaQ Dq p tau mu), (v787 B thetaQ Dq p tau mu), (v788 B thetaQ Dq p tau mu), (v789 B thetaQ Dq p tau mu), (v790 B thetaQ Dq p tau mu), (v791 B thetaQ Dq p tau mu), (v792 B thetaQ Dq p tau mu), (v793 B thetaQ Dq p tau mu), (v794 B thetaQ Dq p tau mu), (v795 B thetaQ Dq p tau mu), (v796 B thetaQ Dq p tau mu), (v797 B thetaQ Dq p tau mu), (v798 B thetaQ Dq p tau mu), (v799 B thetaQ Dq p tau mu), (v800 B thetaQ Dq p tau mu), (v801 B thetaQ Dq p tau mu), (v802 B thetaQ Dq p tau mu), (v803 B thetaQ Dq p tau mu), (v804 B thetaQ Dq p tau mu), (v805 B thetaQ Dq p tau mu), (v806 B thetaQ Dq p tau mu), (v807 B thetaQ Dq p tau mu), (v808 B thetaQ Dq p tau mu), (v809 B thetaQ Dq p tau mu), (v810 B thetaQ Dq p tau mu), (v811 B thetaQ Dq p tau mu), (v812 B thetaQ Dq p tau mu), (v813 B thetaQ Dq p tau mu), (v814 B thetaQ Dq p tau mu), (v815 B thetaQ Dq p tau mu), (v816 B thetaQ Dq p tau mu), (v817 B thetaQ Dq p tau mu), (v818 B thetaQ Dq p tau mu), (v819 B thetaQ Dq p tau mu)]) := by
  have hs : (skeleton B thetaQ Dq).take 820 = (skeleton B thetaQ Dq).take 819 ++
      [(skeleton B thetaQ Dq).getD 819 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_819 B thetaQ Dq p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_821 (B : Fin 1080 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ Dq).take 821) = some (DirectCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu ++ [(v754 B thetaQ Dq p tau mu), (v755 B thetaQ Dq p tau mu), (v756 B thetaQ Dq p tau mu), (v757 B thetaQ Dq p tau mu), (v758 B thetaQ Dq p tau mu), (v759 B thetaQ Dq p tau mu), (v760 B thetaQ Dq p tau mu), (v761 B thetaQ Dq p tau mu), (v762 B thetaQ Dq p tau mu), (v763 B thetaQ Dq p tau mu), (v764 B thetaQ Dq p tau mu), (v765 B thetaQ Dq p tau mu), (v766 B thetaQ Dq p tau mu), (v767 B thetaQ Dq p tau mu), (v768 B thetaQ Dq p tau mu), (v769 B thetaQ Dq p tau mu), (v770 B thetaQ Dq p tau mu), (v771 B thetaQ Dq p tau mu), (v772 B thetaQ Dq p tau mu), (v773 B thetaQ Dq p tau mu), (v774 B thetaQ Dq p tau mu), (v775 B thetaQ Dq p tau mu), (v776 B thetaQ Dq p tau mu), (v777 B thetaQ Dq p tau mu), (v778 B thetaQ Dq p tau mu), (v779 B thetaQ Dq p tau mu), (v780 B thetaQ Dq p tau mu), (v781 B thetaQ Dq p tau mu), (v782 B thetaQ Dq p tau mu), (v783 B thetaQ Dq p tau mu), (v784 B thetaQ Dq p tau mu), (v785 B thetaQ Dq p tau mu), (v786 B thetaQ Dq p tau mu), (v787 B thetaQ Dq p tau mu), (v788 B thetaQ Dq p tau mu), (v789 B thetaQ Dq p tau mu), (v790 B thetaQ Dq p tau mu), (v791 B thetaQ Dq p tau mu), (v792 B thetaQ Dq p tau mu), (v793 B thetaQ Dq p tau mu), (v794 B thetaQ Dq p tau mu), (v795 B thetaQ Dq p tau mu), (v796 B thetaQ Dq p tau mu), (v797 B thetaQ Dq p tau mu), (v798 B thetaQ Dq p tau mu), (v799 B thetaQ Dq p tau mu), (v800 B thetaQ Dq p tau mu), (v801 B thetaQ Dq p tau mu), (v802 B thetaQ Dq p tau mu), (v803 B thetaQ Dq p tau mu), (v804 B thetaQ Dq p tau mu), (v805 B thetaQ Dq p tau mu), (v806 B thetaQ Dq p tau mu), (v807 B thetaQ Dq p tau mu), (v808 B thetaQ Dq p tau mu), (v809 B thetaQ Dq p tau mu), (v810 B thetaQ Dq p tau mu), (v811 B thetaQ Dq p tau mu), (v812 B thetaQ Dq p tau mu), (v813 B thetaQ Dq p tau mu), (v814 B thetaQ Dq p tau mu), (v815 B thetaQ Dq p tau mu), (v816 B thetaQ Dq p tau mu), (v817 B thetaQ Dq p tau mu), (v818 B thetaQ Dq p tau mu), (v819 B thetaQ Dq p tau mu), (v820 B thetaQ Dq p tau mu)]) := by
  have hs : (skeleton B thetaQ Dq).take 821 = (skeleton B thetaQ Dq).take 820 ++
      [(skeleton B thetaQ Dq).getD 820 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_820 B thetaQ Dq p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_822 (B : Fin 1080 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ Dq).take 822) = some (DirectCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu ++ [(v754 B thetaQ Dq p tau mu), (v755 B thetaQ Dq p tau mu), (v756 B thetaQ Dq p tau mu), (v757 B thetaQ Dq p tau mu), (v758 B thetaQ Dq p tau mu), (v759 B thetaQ Dq p tau mu), (v760 B thetaQ Dq p tau mu), (v761 B thetaQ Dq p tau mu), (v762 B thetaQ Dq p tau mu), (v763 B thetaQ Dq p tau mu), (v764 B thetaQ Dq p tau mu), (v765 B thetaQ Dq p tau mu), (v766 B thetaQ Dq p tau mu), (v767 B thetaQ Dq p tau mu), (v768 B thetaQ Dq p tau mu), (v769 B thetaQ Dq p tau mu), (v770 B thetaQ Dq p tau mu), (v771 B thetaQ Dq p tau mu), (v772 B thetaQ Dq p tau mu), (v773 B thetaQ Dq p tau mu), (v774 B thetaQ Dq p tau mu), (v775 B thetaQ Dq p tau mu), (v776 B thetaQ Dq p tau mu), (v777 B thetaQ Dq p tau mu), (v778 B thetaQ Dq p tau mu), (v779 B thetaQ Dq p tau mu), (v780 B thetaQ Dq p tau mu), (v781 B thetaQ Dq p tau mu), (v782 B thetaQ Dq p tau mu), (v783 B thetaQ Dq p tau mu), (v784 B thetaQ Dq p tau mu), (v785 B thetaQ Dq p tau mu), (v786 B thetaQ Dq p tau mu), (v787 B thetaQ Dq p tau mu), (v788 B thetaQ Dq p tau mu), (v789 B thetaQ Dq p tau mu), (v790 B thetaQ Dq p tau mu), (v791 B thetaQ Dq p tau mu), (v792 B thetaQ Dq p tau mu), (v793 B thetaQ Dq p tau mu), (v794 B thetaQ Dq p tau mu), (v795 B thetaQ Dq p tau mu), (v796 B thetaQ Dq p tau mu), (v797 B thetaQ Dq p tau mu), (v798 B thetaQ Dq p tau mu), (v799 B thetaQ Dq p tau mu), (v800 B thetaQ Dq p tau mu), (v801 B thetaQ Dq p tau mu), (v802 B thetaQ Dq p tau mu), (v803 B thetaQ Dq p tau mu), (v804 B thetaQ Dq p tau mu), (v805 B thetaQ Dq p tau mu), (v806 B thetaQ Dq p tau mu), (v807 B thetaQ Dq p tau mu), (v808 B thetaQ Dq p tau mu), (v809 B thetaQ Dq p tau mu), (v810 B thetaQ Dq p tau mu), (v811 B thetaQ Dq p tau mu), (v812 B thetaQ Dq p tau mu), (v813 B thetaQ Dq p tau mu), (v814 B thetaQ Dq p tau mu), (v815 B thetaQ Dq p tau mu), (v816 B thetaQ Dq p tau mu), (v817 B thetaQ Dq p tau mu), (v818 B thetaQ Dq p tau mu), (v819 B thetaQ Dq p tau mu), (v820 B thetaQ Dq p tau mu), (v821 B thetaQ Dq p tau mu)]) := by
  have hs : (skeleton B thetaQ Dq).take 822 = (skeleton B thetaQ Dq).take 821 ++
      [(skeleton B thetaQ Dq).getD 821 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_821 B thetaQ Dq p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_823 (B : Fin 1080 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ Dq).take 823) = some (DirectCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu ++ [(v754 B thetaQ Dq p tau mu), (v755 B thetaQ Dq p tau mu), (v756 B thetaQ Dq p tau mu), (v757 B thetaQ Dq p tau mu), (v758 B thetaQ Dq p tau mu), (v759 B thetaQ Dq p tau mu), (v760 B thetaQ Dq p tau mu), (v761 B thetaQ Dq p tau mu), (v762 B thetaQ Dq p tau mu), (v763 B thetaQ Dq p tau mu), (v764 B thetaQ Dq p tau mu), (v765 B thetaQ Dq p tau mu), (v766 B thetaQ Dq p tau mu), (v767 B thetaQ Dq p tau mu), (v768 B thetaQ Dq p tau mu), (v769 B thetaQ Dq p tau mu), (v770 B thetaQ Dq p tau mu), (v771 B thetaQ Dq p tau mu), (v772 B thetaQ Dq p tau mu), (v773 B thetaQ Dq p tau mu), (v774 B thetaQ Dq p tau mu), (v775 B thetaQ Dq p tau mu), (v776 B thetaQ Dq p tau mu), (v777 B thetaQ Dq p tau mu), (v778 B thetaQ Dq p tau mu), (v779 B thetaQ Dq p tau mu), (v780 B thetaQ Dq p tau mu), (v781 B thetaQ Dq p tau mu), (v782 B thetaQ Dq p tau mu), (v783 B thetaQ Dq p tau mu), (v784 B thetaQ Dq p tau mu), (v785 B thetaQ Dq p tau mu), (v786 B thetaQ Dq p tau mu), (v787 B thetaQ Dq p tau mu), (v788 B thetaQ Dq p tau mu), (v789 B thetaQ Dq p tau mu), (v790 B thetaQ Dq p tau mu), (v791 B thetaQ Dq p tau mu), (v792 B thetaQ Dq p tau mu), (v793 B thetaQ Dq p tau mu), (v794 B thetaQ Dq p tau mu), (v795 B thetaQ Dq p tau mu), (v796 B thetaQ Dq p tau mu), (v797 B thetaQ Dq p tau mu), (v798 B thetaQ Dq p tau mu), (v799 B thetaQ Dq p tau mu), (v800 B thetaQ Dq p tau mu), (v801 B thetaQ Dq p tau mu), (v802 B thetaQ Dq p tau mu), (v803 B thetaQ Dq p tau mu), (v804 B thetaQ Dq p tau mu), (v805 B thetaQ Dq p tau mu), (v806 B thetaQ Dq p tau mu), (v807 B thetaQ Dq p tau mu), (v808 B thetaQ Dq p tau mu), (v809 B thetaQ Dq p tau mu), (v810 B thetaQ Dq p tau mu), (v811 B thetaQ Dq p tau mu), (v812 B thetaQ Dq p tau mu), (v813 B thetaQ Dq p tau mu), (v814 B thetaQ Dq p tau mu), (v815 B thetaQ Dq p tau mu), (v816 B thetaQ Dq p tau mu), (v817 B thetaQ Dq p tau mu), (v818 B thetaQ Dq p tau mu), (v819 B thetaQ Dq p tau mu), (v820 B thetaQ Dq p tau mu), (v821 B thetaQ Dq p tau mu), (v822 B thetaQ Dq p tau mu)]) := by
  have hs : (skeleton B thetaQ Dq).take 823 = (skeleton B thetaQ Dq).take 822 ++
      [(skeleton B thetaQ Dq).getD 822 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_822 B thetaQ Dq p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_824 (B : Fin 1080 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ Dq).take 824) = some (DirectCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu ++ [(v754 B thetaQ Dq p tau mu), (v755 B thetaQ Dq p tau mu), (v756 B thetaQ Dq p tau mu), (v757 B thetaQ Dq p tau mu), (v758 B thetaQ Dq p tau mu), (v759 B thetaQ Dq p tau mu), (v760 B thetaQ Dq p tau mu), (v761 B thetaQ Dq p tau mu), (v762 B thetaQ Dq p tau mu), (v763 B thetaQ Dq p tau mu), (v764 B thetaQ Dq p tau mu), (v765 B thetaQ Dq p tau mu), (v766 B thetaQ Dq p tau mu), (v767 B thetaQ Dq p tau mu), (v768 B thetaQ Dq p tau mu), (v769 B thetaQ Dq p tau mu), (v770 B thetaQ Dq p tau mu), (v771 B thetaQ Dq p tau mu), (v772 B thetaQ Dq p tau mu), (v773 B thetaQ Dq p tau mu), (v774 B thetaQ Dq p tau mu), (v775 B thetaQ Dq p tau mu), (v776 B thetaQ Dq p tau mu), (v777 B thetaQ Dq p tau mu), (v778 B thetaQ Dq p tau mu), (v779 B thetaQ Dq p tau mu), (v780 B thetaQ Dq p tau mu), (v781 B thetaQ Dq p tau mu), (v782 B thetaQ Dq p tau mu), (v783 B thetaQ Dq p tau mu), (v784 B thetaQ Dq p tau mu), (v785 B thetaQ Dq p tau mu), (v786 B thetaQ Dq p tau mu), (v787 B thetaQ Dq p tau mu), (v788 B thetaQ Dq p tau mu), (v789 B thetaQ Dq p tau mu), (v790 B thetaQ Dq p tau mu), (v791 B thetaQ Dq p tau mu), (v792 B thetaQ Dq p tau mu), (v793 B thetaQ Dq p tau mu), (v794 B thetaQ Dq p tau mu), (v795 B thetaQ Dq p tau mu), (v796 B thetaQ Dq p tau mu), (v797 B thetaQ Dq p tau mu), (v798 B thetaQ Dq p tau mu), (v799 B thetaQ Dq p tau mu), (v800 B thetaQ Dq p tau mu), (v801 B thetaQ Dq p tau mu), (v802 B thetaQ Dq p tau mu), (v803 B thetaQ Dq p tau mu), (v804 B thetaQ Dq p tau mu), (v805 B thetaQ Dq p tau mu), (v806 B thetaQ Dq p tau mu), (v807 B thetaQ Dq p tau mu), (v808 B thetaQ Dq p tau mu), (v809 B thetaQ Dq p tau mu), (v810 B thetaQ Dq p tau mu), (v811 B thetaQ Dq p tau mu), (v812 B thetaQ Dq p tau mu), (v813 B thetaQ Dq p tau mu), (v814 B thetaQ Dq p tau mu), (v815 B thetaQ Dq p tau mu), (v816 B thetaQ Dq p tau mu), (v817 B thetaQ Dq p tau mu), (v818 B thetaQ Dq p tau mu), (v819 B thetaQ Dq p tau mu), (v820 B thetaQ Dq p tau mu), (v821 B thetaQ Dq p tau mu), (v822 B thetaQ Dq p tau mu), (v823 B thetaQ Dq p tau mu)]) := by
  have hs : (skeleton B thetaQ Dq).take 824 = (skeleton B thetaQ Dq).take 823 ++
      [(skeleton B thetaQ Dq).getD 823 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_823 B thetaQ Dq p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_825 (B : Fin 1080 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ Dq).take 825) = some (DirectCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu ++ [(v754 B thetaQ Dq p tau mu), (v755 B thetaQ Dq p tau mu), (v756 B thetaQ Dq p tau mu), (v757 B thetaQ Dq p tau mu), (v758 B thetaQ Dq p tau mu), (v759 B thetaQ Dq p tau mu), (v760 B thetaQ Dq p tau mu), (v761 B thetaQ Dq p tau mu), (v762 B thetaQ Dq p tau mu), (v763 B thetaQ Dq p tau mu), (v764 B thetaQ Dq p tau mu), (v765 B thetaQ Dq p tau mu), (v766 B thetaQ Dq p tau mu), (v767 B thetaQ Dq p tau mu), (v768 B thetaQ Dq p tau mu), (v769 B thetaQ Dq p tau mu), (v770 B thetaQ Dq p tau mu), (v771 B thetaQ Dq p tau mu), (v772 B thetaQ Dq p tau mu), (v773 B thetaQ Dq p tau mu), (v774 B thetaQ Dq p tau mu), (v775 B thetaQ Dq p tau mu), (v776 B thetaQ Dq p tau mu), (v777 B thetaQ Dq p tau mu), (v778 B thetaQ Dq p tau mu), (v779 B thetaQ Dq p tau mu), (v780 B thetaQ Dq p tau mu), (v781 B thetaQ Dq p tau mu), (v782 B thetaQ Dq p tau mu), (v783 B thetaQ Dq p tau mu), (v784 B thetaQ Dq p tau mu), (v785 B thetaQ Dq p tau mu), (v786 B thetaQ Dq p tau mu), (v787 B thetaQ Dq p tau mu), (v788 B thetaQ Dq p tau mu), (v789 B thetaQ Dq p tau mu), (v790 B thetaQ Dq p tau mu), (v791 B thetaQ Dq p tau mu), (v792 B thetaQ Dq p tau mu), (v793 B thetaQ Dq p tau mu), (v794 B thetaQ Dq p tau mu), (v795 B thetaQ Dq p tau mu), (v796 B thetaQ Dq p tau mu), (v797 B thetaQ Dq p tau mu), (v798 B thetaQ Dq p tau mu), (v799 B thetaQ Dq p tau mu), (v800 B thetaQ Dq p tau mu), (v801 B thetaQ Dq p tau mu), (v802 B thetaQ Dq p tau mu), (v803 B thetaQ Dq p tau mu), (v804 B thetaQ Dq p tau mu), (v805 B thetaQ Dq p tau mu), (v806 B thetaQ Dq p tau mu), (v807 B thetaQ Dq p tau mu), (v808 B thetaQ Dq p tau mu), (v809 B thetaQ Dq p tau mu), (v810 B thetaQ Dq p tau mu), (v811 B thetaQ Dq p tau mu), (v812 B thetaQ Dq p tau mu), (v813 B thetaQ Dq p tau mu), (v814 B thetaQ Dq p tau mu), (v815 B thetaQ Dq p tau mu), (v816 B thetaQ Dq p tau mu), (v817 B thetaQ Dq p tau mu), (v818 B thetaQ Dq p tau mu), (v819 B thetaQ Dq p tau mu), (v820 B thetaQ Dq p tau mu), (v821 B thetaQ Dq p tau mu), (v822 B thetaQ Dq p tau mu), (v823 B thetaQ Dq p tau mu), (v824 B thetaQ Dq p tau mu)]) := by
  have hs : (skeleton B thetaQ Dq).take 825 = (skeleton B thetaQ Dq).take 824 ++
      [(skeleton B thetaQ Dq).getD 824 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_824 B thetaQ Dq p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_826 (B : Fin 1080 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ Dq).take 826) = some (DirectCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu ++ [(v754 B thetaQ Dq p tau mu), (v755 B thetaQ Dq p tau mu), (v756 B thetaQ Dq p tau mu), (v757 B thetaQ Dq p tau mu), (v758 B thetaQ Dq p tau mu), (v759 B thetaQ Dq p tau mu), (v760 B thetaQ Dq p tau mu), (v761 B thetaQ Dq p tau mu), (v762 B thetaQ Dq p tau mu), (v763 B thetaQ Dq p tau mu), (v764 B thetaQ Dq p tau mu), (v765 B thetaQ Dq p tau mu), (v766 B thetaQ Dq p tau mu), (v767 B thetaQ Dq p tau mu), (v768 B thetaQ Dq p tau mu), (v769 B thetaQ Dq p tau mu), (v770 B thetaQ Dq p tau mu), (v771 B thetaQ Dq p tau mu), (v772 B thetaQ Dq p tau mu), (v773 B thetaQ Dq p tau mu), (v774 B thetaQ Dq p tau mu), (v775 B thetaQ Dq p tau mu), (v776 B thetaQ Dq p tau mu), (v777 B thetaQ Dq p tau mu), (v778 B thetaQ Dq p tau mu), (v779 B thetaQ Dq p tau mu), (v780 B thetaQ Dq p tau mu), (v781 B thetaQ Dq p tau mu), (v782 B thetaQ Dq p tau mu), (v783 B thetaQ Dq p tau mu), (v784 B thetaQ Dq p tau mu), (v785 B thetaQ Dq p tau mu), (v786 B thetaQ Dq p tau mu), (v787 B thetaQ Dq p tau mu), (v788 B thetaQ Dq p tau mu), (v789 B thetaQ Dq p tau mu), (v790 B thetaQ Dq p tau mu), (v791 B thetaQ Dq p tau mu), (v792 B thetaQ Dq p tau mu), (v793 B thetaQ Dq p tau mu), (v794 B thetaQ Dq p tau mu), (v795 B thetaQ Dq p tau mu), (v796 B thetaQ Dq p tau mu), (v797 B thetaQ Dq p tau mu), (v798 B thetaQ Dq p tau mu), (v799 B thetaQ Dq p tau mu), (v800 B thetaQ Dq p tau mu), (v801 B thetaQ Dq p tau mu), (v802 B thetaQ Dq p tau mu), (v803 B thetaQ Dq p tau mu), (v804 B thetaQ Dq p tau mu), (v805 B thetaQ Dq p tau mu), (v806 B thetaQ Dq p tau mu), (v807 B thetaQ Dq p tau mu), (v808 B thetaQ Dq p tau mu), (v809 B thetaQ Dq p tau mu), (v810 B thetaQ Dq p tau mu), (v811 B thetaQ Dq p tau mu), (v812 B thetaQ Dq p tau mu), (v813 B thetaQ Dq p tau mu), (v814 B thetaQ Dq p tau mu), (v815 B thetaQ Dq p tau mu), (v816 B thetaQ Dq p tau mu), (v817 B thetaQ Dq p tau mu), (v818 B thetaQ Dq p tau mu), (v819 B thetaQ Dq p tau mu), (v820 B thetaQ Dq p tau mu), (v821 B thetaQ Dq p tau mu), (v822 B thetaQ Dq p tau mu), (v823 B thetaQ Dq p tau mu), (v824 B thetaQ Dq p tau mu), (v825 B thetaQ Dq p tau mu)]) := by
  have hs : (skeleton B thetaQ Dq).take 826 = (skeleton B thetaQ Dq).take 825 ++
      [(skeleton B thetaQ Dq).getD 825 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_825 B thetaQ Dq p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_827 (B : Fin 1080 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ Dq).take 827) = some (DirectCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu ++ [(v754 B thetaQ Dq p tau mu), (v755 B thetaQ Dq p tau mu), (v756 B thetaQ Dq p tau mu), (v757 B thetaQ Dq p tau mu), (v758 B thetaQ Dq p tau mu), (v759 B thetaQ Dq p tau mu), (v760 B thetaQ Dq p tau mu), (v761 B thetaQ Dq p tau mu), (v762 B thetaQ Dq p tau mu), (v763 B thetaQ Dq p tau mu), (v764 B thetaQ Dq p tau mu), (v765 B thetaQ Dq p tau mu), (v766 B thetaQ Dq p tau mu), (v767 B thetaQ Dq p tau mu), (v768 B thetaQ Dq p tau mu), (v769 B thetaQ Dq p tau mu), (v770 B thetaQ Dq p tau mu), (v771 B thetaQ Dq p tau mu), (v772 B thetaQ Dq p tau mu), (v773 B thetaQ Dq p tau mu), (v774 B thetaQ Dq p tau mu), (v775 B thetaQ Dq p tau mu), (v776 B thetaQ Dq p tau mu), (v777 B thetaQ Dq p tau mu), (v778 B thetaQ Dq p tau mu), (v779 B thetaQ Dq p tau mu), (v780 B thetaQ Dq p tau mu), (v781 B thetaQ Dq p tau mu), (v782 B thetaQ Dq p tau mu), (v783 B thetaQ Dq p tau mu), (v784 B thetaQ Dq p tau mu), (v785 B thetaQ Dq p tau mu), (v786 B thetaQ Dq p tau mu), (v787 B thetaQ Dq p tau mu), (v788 B thetaQ Dq p tau mu), (v789 B thetaQ Dq p tau mu), (v790 B thetaQ Dq p tau mu), (v791 B thetaQ Dq p tau mu), (v792 B thetaQ Dq p tau mu), (v793 B thetaQ Dq p tau mu), (v794 B thetaQ Dq p tau mu), (v795 B thetaQ Dq p tau mu), (v796 B thetaQ Dq p tau mu), (v797 B thetaQ Dq p tau mu), (v798 B thetaQ Dq p tau mu), (v799 B thetaQ Dq p tau mu), (v800 B thetaQ Dq p tau mu), (v801 B thetaQ Dq p tau mu), (v802 B thetaQ Dq p tau mu), (v803 B thetaQ Dq p tau mu), (v804 B thetaQ Dq p tau mu), (v805 B thetaQ Dq p tau mu), (v806 B thetaQ Dq p tau mu), (v807 B thetaQ Dq p tau mu), (v808 B thetaQ Dq p tau mu), (v809 B thetaQ Dq p tau mu), (v810 B thetaQ Dq p tau mu), (v811 B thetaQ Dq p tau mu), (v812 B thetaQ Dq p tau mu), (v813 B thetaQ Dq p tau mu), (v814 B thetaQ Dq p tau mu), (v815 B thetaQ Dq p tau mu), (v816 B thetaQ Dq p tau mu), (v817 B thetaQ Dq p tau mu), (v818 B thetaQ Dq p tau mu), (v819 B thetaQ Dq p tau mu), (v820 B thetaQ Dq p tau mu), (v821 B thetaQ Dq p tau mu), (v822 B thetaQ Dq p tau mu), (v823 B thetaQ Dq p tau mu), (v824 B thetaQ Dq p tau mu), (v825 B thetaQ Dq p tau mu), (v826 B thetaQ Dq p tau mu)]) := by
  have hs : (skeleton B thetaQ Dq).take 827 = (skeleton B thetaQ Dq).take 826 ++
      [(skeleton B thetaQ Dq).getD 826 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_826 B thetaQ Dq p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_828 (B : Fin 1080 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ Dq).take 828) = some (DirectCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu ++ [(v754 B thetaQ Dq p tau mu), (v755 B thetaQ Dq p tau mu), (v756 B thetaQ Dq p tau mu), (v757 B thetaQ Dq p tau mu), (v758 B thetaQ Dq p tau mu), (v759 B thetaQ Dq p tau mu), (v760 B thetaQ Dq p tau mu), (v761 B thetaQ Dq p tau mu), (v762 B thetaQ Dq p tau mu), (v763 B thetaQ Dq p tau mu), (v764 B thetaQ Dq p tau mu), (v765 B thetaQ Dq p tau mu), (v766 B thetaQ Dq p tau mu), (v767 B thetaQ Dq p tau mu), (v768 B thetaQ Dq p tau mu), (v769 B thetaQ Dq p tau mu), (v770 B thetaQ Dq p tau mu), (v771 B thetaQ Dq p tau mu), (v772 B thetaQ Dq p tau mu), (v773 B thetaQ Dq p tau mu), (v774 B thetaQ Dq p tau mu), (v775 B thetaQ Dq p tau mu), (v776 B thetaQ Dq p tau mu), (v777 B thetaQ Dq p tau mu), (v778 B thetaQ Dq p tau mu), (v779 B thetaQ Dq p tau mu), (v780 B thetaQ Dq p tau mu), (v781 B thetaQ Dq p tau mu), (v782 B thetaQ Dq p tau mu), (v783 B thetaQ Dq p tau mu), (v784 B thetaQ Dq p tau mu), (v785 B thetaQ Dq p tau mu), (v786 B thetaQ Dq p tau mu), (v787 B thetaQ Dq p tau mu), (v788 B thetaQ Dq p tau mu), (v789 B thetaQ Dq p tau mu), (v790 B thetaQ Dq p tau mu), (v791 B thetaQ Dq p tau mu), (v792 B thetaQ Dq p tau mu), (v793 B thetaQ Dq p tau mu), (v794 B thetaQ Dq p tau mu), (v795 B thetaQ Dq p tau mu), (v796 B thetaQ Dq p tau mu), (v797 B thetaQ Dq p tau mu), (v798 B thetaQ Dq p tau mu), (v799 B thetaQ Dq p tau mu), (v800 B thetaQ Dq p tau mu), (v801 B thetaQ Dq p tau mu), (v802 B thetaQ Dq p tau mu), (v803 B thetaQ Dq p tau mu), (v804 B thetaQ Dq p tau mu), (v805 B thetaQ Dq p tau mu), (v806 B thetaQ Dq p tau mu), (v807 B thetaQ Dq p tau mu), (v808 B thetaQ Dq p tau mu), (v809 B thetaQ Dq p tau mu), (v810 B thetaQ Dq p tau mu), (v811 B thetaQ Dq p tau mu), (v812 B thetaQ Dq p tau mu), (v813 B thetaQ Dq p tau mu), (v814 B thetaQ Dq p tau mu), (v815 B thetaQ Dq p tau mu), (v816 B thetaQ Dq p tau mu), (v817 B thetaQ Dq p tau mu), (v818 B thetaQ Dq p tau mu), (v819 B thetaQ Dq p tau mu), (v820 B thetaQ Dq p tau mu), (v821 B thetaQ Dq p tau mu), (v822 B thetaQ Dq p tau mu), (v823 B thetaQ Dq p tau mu), (v824 B thetaQ Dq p tau mu), (v825 B thetaQ Dq p tau mu), (v826 B thetaQ Dq p tau mu), (v827 B thetaQ Dq p tau mu)]) := by
  have hs : (skeleton B thetaQ Dq).take 828 = (skeleton B thetaQ Dq).take 827 ++
      [(skeleton B thetaQ Dq).getD 827 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_827 B thetaQ Dq p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_829 (B : Fin 1080 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ Dq).take 829) = some (DirectCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu ++ [(v754 B thetaQ Dq p tau mu), (v755 B thetaQ Dq p tau mu), (v756 B thetaQ Dq p tau mu), (v757 B thetaQ Dq p tau mu), (v758 B thetaQ Dq p tau mu), (v759 B thetaQ Dq p tau mu), (v760 B thetaQ Dq p tau mu), (v761 B thetaQ Dq p tau mu), (v762 B thetaQ Dq p tau mu), (v763 B thetaQ Dq p tau mu), (v764 B thetaQ Dq p tau mu), (v765 B thetaQ Dq p tau mu), (v766 B thetaQ Dq p tau mu), (v767 B thetaQ Dq p tau mu), (v768 B thetaQ Dq p tau mu), (v769 B thetaQ Dq p tau mu), (v770 B thetaQ Dq p tau mu), (v771 B thetaQ Dq p tau mu), (v772 B thetaQ Dq p tau mu), (v773 B thetaQ Dq p tau mu), (v774 B thetaQ Dq p tau mu), (v775 B thetaQ Dq p tau mu), (v776 B thetaQ Dq p tau mu), (v777 B thetaQ Dq p tau mu), (v778 B thetaQ Dq p tau mu), (v779 B thetaQ Dq p tau mu), (v780 B thetaQ Dq p tau mu), (v781 B thetaQ Dq p tau mu), (v782 B thetaQ Dq p tau mu), (v783 B thetaQ Dq p tau mu), (v784 B thetaQ Dq p tau mu), (v785 B thetaQ Dq p tau mu), (v786 B thetaQ Dq p tau mu), (v787 B thetaQ Dq p tau mu), (v788 B thetaQ Dq p tau mu), (v789 B thetaQ Dq p tau mu), (v790 B thetaQ Dq p tau mu), (v791 B thetaQ Dq p tau mu), (v792 B thetaQ Dq p tau mu), (v793 B thetaQ Dq p tau mu), (v794 B thetaQ Dq p tau mu), (v795 B thetaQ Dq p tau mu), (v796 B thetaQ Dq p tau mu), (v797 B thetaQ Dq p tau mu), (v798 B thetaQ Dq p tau mu), (v799 B thetaQ Dq p tau mu), (v800 B thetaQ Dq p tau mu), (v801 B thetaQ Dq p tau mu), (v802 B thetaQ Dq p tau mu), (v803 B thetaQ Dq p tau mu), (v804 B thetaQ Dq p tau mu), (v805 B thetaQ Dq p tau mu), (v806 B thetaQ Dq p tau mu), (v807 B thetaQ Dq p tau mu), (v808 B thetaQ Dq p tau mu), (v809 B thetaQ Dq p tau mu), (v810 B thetaQ Dq p tau mu), (v811 B thetaQ Dq p tau mu), (v812 B thetaQ Dq p tau mu), (v813 B thetaQ Dq p tau mu), (v814 B thetaQ Dq p tau mu), (v815 B thetaQ Dq p tau mu), (v816 B thetaQ Dq p tau mu), (v817 B thetaQ Dq p tau mu), (v818 B thetaQ Dq p tau mu), (v819 B thetaQ Dq p tau mu), (v820 B thetaQ Dq p tau mu), (v821 B thetaQ Dq p tau mu), (v822 B thetaQ Dq p tau mu), (v823 B thetaQ Dq p tau mu), (v824 B thetaQ Dq p tau mu), (v825 B thetaQ Dq p tau mu), (v826 B thetaQ Dq p tau mu), (v827 B thetaQ Dq p tau mu), (v828 B thetaQ Dq p tau mu)]) := by
  have hs : (skeleton B thetaQ Dq).take 829 = (skeleton B thetaQ Dq).take 828 ++
      [(skeleton B thetaQ Dq).getD 828 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_828 B thetaQ Dq p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_830 (B : Fin 1080 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ Dq).take 830) = some (DirectCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu ++ [(v754 B thetaQ Dq p tau mu), (v755 B thetaQ Dq p tau mu), (v756 B thetaQ Dq p tau mu), (v757 B thetaQ Dq p tau mu), (v758 B thetaQ Dq p tau mu), (v759 B thetaQ Dq p tau mu), (v760 B thetaQ Dq p tau mu), (v761 B thetaQ Dq p tau mu), (v762 B thetaQ Dq p tau mu), (v763 B thetaQ Dq p tau mu), (v764 B thetaQ Dq p tau mu), (v765 B thetaQ Dq p tau mu), (v766 B thetaQ Dq p tau mu), (v767 B thetaQ Dq p tau mu), (v768 B thetaQ Dq p tau mu), (v769 B thetaQ Dq p tau mu), (v770 B thetaQ Dq p tau mu), (v771 B thetaQ Dq p tau mu), (v772 B thetaQ Dq p tau mu), (v773 B thetaQ Dq p tau mu), (v774 B thetaQ Dq p tau mu), (v775 B thetaQ Dq p tau mu), (v776 B thetaQ Dq p tau mu), (v777 B thetaQ Dq p tau mu), (v778 B thetaQ Dq p tau mu), (v779 B thetaQ Dq p tau mu), (v780 B thetaQ Dq p tau mu), (v781 B thetaQ Dq p tau mu), (v782 B thetaQ Dq p tau mu), (v783 B thetaQ Dq p tau mu), (v784 B thetaQ Dq p tau mu), (v785 B thetaQ Dq p tau mu), (v786 B thetaQ Dq p tau mu), (v787 B thetaQ Dq p tau mu), (v788 B thetaQ Dq p tau mu), (v789 B thetaQ Dq p tau mu), (v790 B thetaQ Dq p tau mu), (v791 B thetaQ Dq p tau mu), (v792 B thetaQ Dq p tau mu), (v793 B thetaQ Dq p tau mu), (v794 B thetaQ Dq p tau mu), (v795 B thetaQ Dq p tau mu), (v796 B thetaQ Dq p tau mu), (v797 B thetaQ Dq p tau mu), (v798 B thetaQ Dq p tau mu), (v799 B thetaQ Dq p tau mu), (v800 B thetaQ Dq p tau mu), (v801 B thetaQ Dq p tau mu), (v802 B thetaQ Dq p tau mu), (v803 B thetaQ Dq p tau mu), (v804 B thetaQ Dq p tau mu), (v805 B thetaQ Dq p tau mu), (v806 B thetaQ Dq p tau mu), (v807 B thetaQ Dq p tau mu), (v808 B thetaQ Dq p tau mu), (v809 B thetaQ Dq p tau mu), (v810 B thetaQ Dq p tau mu), (v811 B thetaQ Dq p tau mu), (v812 B thetaQ Dq p tau mu), (v813 B thetaQ Dq p tau mu), (v814 B thetaQ Dq p tau mu), (v815 B thetaQ Dq p tau mu), (v816 B thetaQ Dq p tau mu), (v817 B thetaQ Dq p tau mu), (v818 B thetaQ Dq p tau mu), (v819 B thetaQ Dq p tau mu), (v820 B thetaQ Dq p tau mu), (v821 B thetaQ Dq p tau mu), (v822 B thetaQ Dq p tau mu), (v823 B thetaQ Dq p tau mu), (v824 B thetaQ Dq p tau mu), (v825 B thetaQ Dq p tau mu), (v826 B thetaQ Dq p tau mu), (v827 B thetaQ Dq p tau mu), (v828 B thetaQ Dq p tau mu), (v829 B thetaQ Dq p tau mu)]) := by
  have hs : (skeleton B thetaQ Dq).take 830 = (skeleton B thetaQ Dq).take 829 ++
      [(skeleton B thetaQ Dq).getD 829 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_829 B thetaQ Dq p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_831 (B : Fin 1080 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ Dq).take 831) = some (DirectCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu ++ [(v754 B thetaQ Dq p tau mu), (v755 B thetaQ Dq p tau mu), (v756 B thetaQ Dq p tau mu), (v757 B thetaQ Dq p tau mu), (v758 B thetaQ Dq p tau mu), (v759 B thetaQ Dq p tau mu), (v760 B thetaQ Dq p tau mu), (v761 B thetaQ Dq p tau mu), (v762 B thetaQ Dq p tau mu), (v763 B thetaQ Dq p tau mu), (v764 B thetaQ Dq p tau mu), (v765 B thetaQ Dq p tau mu), (v766 B thetaQ Dq p tau mu), (v767 B thetaQ Dq p tau mu), (v768 B thetaQ Dq p tau mu), (v769 B thetaQ Dq p tau mu), (v770 B thetaQ Dq p tau mu), (v771 B thetaQ Dq p tau mu), (v772 B thetaQ Dq p tau mu), (v773 B thetaQ Dq p tau mu), (v774 B thetaQ Dq p tau mu), (v775 B thetaQ Dq p tau mu), (v776 B thetaQ Dq p tau mu), (v777 B thetaQ Dq p tau mu), (v778 B thetaQ Dq p tau mu), (v779 B thetaQ Dq p tau mu), (v780 B thetaQ Dq p tau mu), (v781 B thetaQ Dq p tau mu), (v782 B thetaQ Dq p tau mu), (v783 B thetaQ Dq p tau mu), (v784 B thetaQ Dq p tau mu), (v785 B thetaQ Dq p tau mu), (v786 B thetaQ Dq p tau mu), (v787 B thetaQ Dq p tau mu), (v788 B thetaQ Dq p tau mu), (v789 B thetaQ Dq p tau mu), (v790 B thetaQ Dq p tau mu), (v791 B thetaQ Dq p tau mu), (v792 B thetaQ Dq p tau mu), (v793 B thetaQ Dq p tau mu), (v794 B thetaQ Dq p tau mu), (v795 B thetaQ Dq p tau mu), (v796 B thetaQ Dq p tau mu), (v797 B thetaQ Dq p tau mu), (v798 B thetaQ Dq p tau mu), (v799 B thetaQ Dq p tau mu), (v800 B thetaQ Dq p tau mu), (v801 B thetaQ Dq p tau mu), (v802 B thetaQ Dq p tau mu), (v803 B thetaQ Dq p tau mu), (v804 B thetaQ Dq p tau mu), (v805 B thetaQ Dq p tau mu), (v806 B thetaQ Dq p tau mu), (v807 B thetaQ Dq p tau mu), (v808 B thetaQ Dq p tau mu), (v809 B thetaQ Dq p tau mu), (v810 B thetaQ Dq p tau mu), (v811 B thetaQ Dq p tau mu), (v812 B thetaQ Dq p tau mu), (v813 B thetaQ Dq p tau mu), (v814 B thetaQ Dq p tau mu), (v815 B thetaQ Dq p tau mu), (v816 B thetaQ Dq p tau mu), (v817 B thetaQ Dq p tau mu), (v818 B thetaQ Dq p tau mu), (v819 B thetaQ Dq p tau mu), (v820 B thetaQ Dq p tau mu), (v821 B thetaQ Dq p tau mu), (v822 B thetaQ Dq p tau mu), (v823 B thetaQ Dq p tau mu), (v824 B thetaQ Dq p tau mu), (v825 B thetaQ Dq p tau mu), (v826 B thetaQ Dq p tau mu), (v827 B thetaQ Dq p tau mu), (v828 B thetaQ Dq p tau mu), (v829 B thetaQ Dq p tau mu), (v830 B thetaQ Dq p tau mu)]) := by
  have hs : (skeleton B thetaQ Dq).take 831 = (skeleton B thetaQ Dq).take 830 ++
      [(skeleton B thetaQ Dq).getD 830 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_830 B thetaQ Dq p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_832 (B : Fin 1080 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ Dq).take 832) = some (DirectCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu ++ [(v754 B thetaQ Dq p tau mu), (v755 B thetaQ Dq p tau mu), (v756 B thetaQ Dq p tau mu), (v757 B thetaQ Dq p tau mu), (v758 B thetaQ Dq p tau mu), (v759 B thetaQ Dq p tau mu), (v760 B thetaQ Dq p tau mu), (v761 B thetaQ Dq p tau mu), (v762 B thetaQ Dq p tau mu), (v763 B thetaQ Dq p tau mu), (v764 B thetaQ Dq p tau mu), (v765 B thetaQ Dq p tau mu), (v766 B thetaQ Dq p tau mu), (v767 B thetaQ Dq p tau mu), (v768 B thetaQ Dq p tau mu), (v769 B thetaQ Dq p tau mu), (v770 B thetaQ Dq p tau mu), (v771 B thetaQ Dq p tau mu), (v772 B thetaQ Dq p tau mu), (v773 B thetaQ Dq p tau mu), (v774 B thetaQ Dq p tau mu), (v775 B thetaQ Dq p tau mu), (v776 B thetaQ Dq p tau mu), (v777 B thetaQ Dq p tau mu), (v778 B thetaQ Dq p tau mu), (v779 B thetaQ Dq p tau mu), (v780 B thetaQ Dq p tau mu), (v781 B thetaQ Dq p tau mu), (v782 B thetaQ Dq p tau mu), (v783 B thetaQ Dq p tau mu), (v784 B thetaQ Dq p tau mu), (v785 B thetaQ Dq p tau mu), (v786 B thetaQ Dq p tau mu), (v787 B thetaQ Dq p tau mu), (v788 B thetaQ Dq p tau mu), (v789 B thetaQ Dq p tau mu), (v790 B thetaQ Dq p tau mu), (v791 B thetaQ Dq p tau mu), (v792 B thetaQ Dq p tau mu), (v793 B thetaQ Dq p tau mu), (v794 B thetaQ Dq p tau mu), (v795 B thetaQ Dq p tau mu), (v796 B thetaQ Dq p tau mu), (v797 B thetaQ Dq p tau mu), (v798 B thetaQ Dq p tau mu), (v799 B thetaQ Dq p tau mu), (v800 B thetaQ Dq p tau mu), (v801 B thetaQ Dq p tau mu), (v802 B thetaQ Dq p tau mu), (v803 B thetaQ Dq p tau mu), (v804 B thetaQ Dq p tau mu), (v805 B thetaQ Dq p tau mu), (v806 B thetaQ Dq p tau mu), (v807 B thetaQ Dq p tau mu), (v808 B thetaQ Dq p tau mu), (v809 B thetaQ Dq p tau mu), (v810 B thetaQ Dq p tau mu), (v811 B thetaQ Dq p tau mu), (v812 B thetaQ Dq p tau mu), (v813 B thetaQ Dq p tau mu), (v814 B thetaQ Dq p tau mu), (v815 B thetaQ Dq p tau mu), (v816 B thetaQ Dq p tau mu), (v817 B thetaQ Dq p tau mu), (v818 B thetaQ Dq p tau mu), (v819 B thetaQ Dq p tau mu), (v820 B thetaQ Dq p tau mu), (v821 B thetaQ Dq p tau mu), (v822 B thetaQ Dq p tau mu), (v823 B thetaQ Dq p tau mu), (v824 B thetaQ Dq p tau mu), (v825 B thetaQ Dq p tau mu), (v826 B thetaQ Dq p tau mu), (v827 B thetaQ Dq p tau mu), (v828 B thetaQ Dq p tau mu), (v829 B thetaQ Dq p tau mu), (v830 B thetaQ Dq p tau mu), (v831 B thetaQ Dq p tau mu)]) := by
  have hs : (skeleton B thetaQ Dq).take 832 = (skeleton B thetaQ Dq).take 831 ++
      [(skeleton B thetaQ Dq).getD 831 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_831 B thetaQ Dq p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem _root_.solution (B : Fin 1080 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ Dq).take 833) = some (DirectCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu ++ [(v754 B thetaQ Dq p tau mu), (v755 B thetaQ Dq p tau mu), (v756 B thetaQ Dq p tau mu), (v757 B thetaQ Dq p tau mu), (v758 B thetaQ Dq p tau mu), (v759 B thetaQ Dq p tau mu), (v760 B thetaQ Dq p tau mu), (v761 B thetaQ Dq p tau mu), (v762 B thetaQ Dq p tau mu), (v763 B thetaQ Dq p tau mu), (v764 B thetaQ Dq p tau mu), (v765 B thetaQ Dq p tau mu), (v766 B thetaQ Dq p tau mu), (v767 B thetaQ Dq p tau mu), (v768 B thetaQ Dq p tau mu), (v769 B thetaQ Dq p tau mu), (v770 B thetaQ Dq p tau mu), (v771 B thetaQ Dq p tau mu), (v772 B thetaQ Dq p tau mu), (v773 B thetaQ Dq p tau mu), (v774 B thetaQ Dq p tau mu), (v775 B thetaQ Dq p tau mu), (v776 B thetaQ Dq p tau mu), (v777 B thetaQ Dq p tau mu), (v778 B thetaQ Dq p tau mu), (v779 B thetaQ Dq p tau mu), (v780 B thetaQ Dq p tau mu), (v781 B thetaQ Dq p tau mu), (v782 B thetaQ Dq p tau mu), (v783 B thetaQ Dq p tau mu), (v784 B thetaQ Dq p tau mu), (v785 B thetaQ Dq p tau mu), (v786 B thetaQ Dq p tau mu), (v787 B thetaQ Dq p tau mu), (v788 B thetaQ Dq p tau mu), (v789 B thetaQ Dq p tau mu), (v790 B thetaQ Dq p tau mu), (v791 B thetaQ Dq p tau mu), (v792 B thetaQ Dq p tau mu), (v793 B thetaQ Dq p tau mu), (v794 B thetaQ Dq p tau mu), (v795 B thetaQ Dq p tau mu), (v796 B thetaQ Dq p tau mu), (v797 B thetaQ Dq p tau mu), (v798 B thetaQ Dq p tau mu), (v799 B thetaQ Dq p tau mu), (v800 B thetaQ Dq p tau mu), (v801 B thetaQ Dq p tau mu), (v802 B thetaQ Dq p tau mu), (v803 B thetaQ Dq p tau mu), (v804 B thetaQ Dq p tau mu), (v805 B thetaQ Dq p tau mu), (v806 B thetaQ Dq p tau mu), (v807 B thetaQ Dq p tau mu), (v808 B thetaQ Dq p tau mu), (v809 B thetaQ Dq p tau mu), (v810 B thetaQ Dq p tau mu), (v811 B thetaQ Dq p tau mu), (v812 B thetaQ Dq p tau mu), (v813 B thetaQ Dq p tau mu), (v814 B thetaQ Dq p tau mu), (v815 B thetaQ Dq p tau mu), (v816 B thetaQ Dq p tau mu), (v817 B thetaQ Dq p tau mu), (v818 B thetaQ Dq p tau mu), (v819 B thetaQ Dq p tau mu), (v820 B thetaQ Dq p tau mu), (v821 B thetaQ Dq p tau mu), (v822 B thetaQ Dq p tau mu), (v823 B thetaQ Dq p tau mu), (v824 B thetaQ Dq p tau mu), (v825 B thetaQ Dq p tau mu), (v826 B thetaQ Dq p tau mu), (v827 B thetaQ Dq p tau mu), (v828 B thetaQ Dq p tau mu), (v829 B thetaQ Dq p tau mu), (v830 B thetaQ Dq p tau mu), (v831 B thetaQ Dq p tau mu), (v832 B thetaQ Dq p tau mu)]) := by
  have hs : (skeleton B thetaQ Dq).take 833 = (skeleton B thetaQ Dq).take 832 ++
      [(skeleton B thetaQ Dq).getD 832 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_832 B thetaQ Dq p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate
