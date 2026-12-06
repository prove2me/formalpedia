-- Prove2me | solution 2 for GlobalTheory.T.bounded_of_smooth_cuspidal_uniform_moderate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T20:44:23.32245+00:00
-- url     : https://prove2.me/submissions/38c2d7e0-543c-4725-a3b7-2ead588105c7

import Mathlib
import Definitions.hex_d1.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BoundedOfSmoothCuspidalUniformModerate
import Definitions.hex_eb.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqTopOfTranslates
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_57.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BoundedOfSmoothCuspidalUniformModerateStatement
import Theorems.hex_f0.hex_e9.Thm_GlobalTheory_CuspDecay_bounded_of_smooth_unifModGrowth


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.DefLift
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.Published.CuspRapidDecay → ∀ (D : D7) (θ : InfFam D) (V : HSp D), IsInfFam θ → ∀ φ : GA D V → ℂ, IsAutFun V φ → GlobalTheory.IndefiniteRowSideFullHecke.HolomorphicParabolicSmoothFunctions.IsSmoothFn V θ φ → GlobalTheory.IndefiniteRowSideFullHecke.HolomorphicParabolicSmoothFunctions.IsUnifModGrowth V θ φ → IsCuspFun V φ → ∃ C : ℝ, ∀ g, ‖φ g‖ ≤ C := by
  first | exact @GlobalTheory.CuspDecay.bounded_of_smooth_unifModGrowth | exact GlobalTheory.CuspDecay.bounded_of_smooth_unifModGrowth | (intros; apply GlobalTheory.CuspDecay.bounded_of_smooth_unifModGrowth <;> assumption)
end _root_.GlobalTheory.T
