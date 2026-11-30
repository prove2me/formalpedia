-- Prove2me | solution 1 for PositivityTheory.Rg.Rsw.L.LPosExt.reC_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T23:50:56.114803+00:00
-- url     : https://prove2.me/submissions/e1b7a1cd-6700-4340-8552-8b39c439da70

import Definitions.hex_13.hex_3a.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LPosExtA
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Definitions.hex_3e.hex_9c.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LPosExtC

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Set MeasureTheory CompactlySupported
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L PositivityTheory.Rg.Rsw.L.LPosExt
variable {X : Type} [TopologicalSpace X]
namespace PositivityTheory.Rg.Rsw.L.LPosExt
theorem _root_.solution (A : Submodule ℂ (X → ℂ)) (hA : ∀ f ∈ A, Continuous f ∧ HasCompactSupport f) :
    Function.Injective (reC A hA) := by
  intro f g hfg
  apply Subtype.ext
  funext x
  have h := congrArg (fun u : C_c(X, ℝ) => u x) hfg
  simp only [reC, LinearMap.coe_mk, AddHom.coe_mk] at h
  exact Complex.ext h ((f.2.2 x).trans (g.2.2 x).symm)
end PositivityTheory.Rg.Rsw.L.LPosExt
