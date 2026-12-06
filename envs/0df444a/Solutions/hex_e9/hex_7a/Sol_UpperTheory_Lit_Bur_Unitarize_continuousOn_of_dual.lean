-- Prove2me | solution 1 for UpperTheory.Lit.Bur.Unitarize.continuousOn_of_dual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-05T18:45:53.647958+00:00
-- url     : https://prove2.me/submissions/25c93e0c-31e3-48db-a288-787b9094ff18

import Mathlib
import Definitions.hex_1c.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselFrameTranslatedPerpOfIsFrame
import Definitions.hex_a0.hex_1c.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_BesselModels_ContIrredCompactUnitaryGroupRepIsUnitarizable
import Theorems.hex_1c.hex_61.Thm_UpperTheory_MU_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.RealBessel GlobalTheory.BesselMapOne Formalism.L2.Theta GlobalTheory.SmVec
open MeasureTheory
open scoped InnerProductSpace ComplexConjugate
noncomputable section
open UpperTheory UpperTheory.Lit UpperTheory.Lit.Bur UpperTheory.Lit.Bur.Unitarize
namespace UpperTheory.Lit.Bur.Unitarize
theorem _root_.solution {X F : Type} [TopologicalSpace X] [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] {s : Set X} {f : X → F}
    (h : ∀ l : Module.Dual ℂ F, ContinuousOn (fun x => l (f x)) s) : ContinuousOn f s := by
  let b := Module.finBasis ℂ F
  have e : f = fun x => ∑ i, b.coord i (f x) • b i := by
    funext x
    exact (b.sum_repr (f x)).symm
  rw [e]
  exact continuousOn_finset_sum _ fun i _ => (h (b.coord i)).smul continuousOn_const
end UpperTheory.Lit.Bur.Unitarize
