-- Prove2me | solution 1 for Formalism.MainNotions.LowestKTypeMultiplicity.smooth_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T12:11:45.969801+00:00
-- url     : https://prove2.me/submissions/187104bb-1270-407b-ae49-a8d6f446201f

import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_2b.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSchur
import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_5e.hex_fa.Def_Formalism_FormalDegreeBessel_FinalBF
import Definitions.hex_23.hex_0b.Def_Formalism_FormalDegreeBessel_FinalDS
import Definitions.hex_e4.hex_89.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CompactHaarRightInvariantInst
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_58.hex_7a.Def_Formalism_FlagUnipotentLattices_AlgebraicIdentityHigherDegree
import Definitions.hex_f9.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LowestKTypeMultiplicity

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal ContDiff
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LowestKTypeMultiplicity
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.BesselShellMomentBounds
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {σ : Mx k r → (H →L[ℂ] H)}
namespace Formalism.MainNotions.LowestKTypeMultiplicity
theorem _root_.solution (c : ℂ) {v : H} (hv : IsSmoothVec (k := k) (r := r) σ v) : IsSmoothVec (k := k) (r := r) σ (c • v) := by
  intro g₀ hg₀
  obtain ⟨U, F, hU, h0, hF, e⟩ := hv g₀ hg₀
  refine ⟨U, fun g => c • F g, hU, h0, hF.const_smul c, fun g hg hgH => ?_⟩
  show σ g (c • v) = c • F g
  rw [map_smul]
  exact congrArg (c • ·) (e g hg hgH)
end Formalism.MainNotions.LowestKTypeMultiplicity
