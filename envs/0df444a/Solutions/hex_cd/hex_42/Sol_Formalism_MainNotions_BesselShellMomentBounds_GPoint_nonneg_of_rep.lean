-- Prove2me | solution 1 for Formalism.MainNotions.BesselShellMomentBounds.GPoint_nonneg_of_rep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T12:07:49.426079+00:00
-- url     : https://prove2.me/submissions/f2110aff-5fdf-4eb5-9d63-464df2ad2060

import Definitions.hex_58.hex_7a.Def_Formalism_FlagUnipotentLattices_AlgebraicIdentityHigherDegree
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_c4.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceEstimates
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_af.hex_b7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RotatedWeightedBound
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Theorems.hex_55.hex_a2.Thm_Formalism_QuantumDeterminants_gNonneg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.BesselShellMomentBounds
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.S.TopsChoicePartA Formalism.MainNotions.S.Pv.Frames
variable (D : D7)
namespace Formalism.MainNotions.BesselShellMomentBounds
theorem _root_.solution {k r : ℕ} (L : LocBessel k r) (γ : Point ℂ (r + 1)) (g : Mx k r) (h : IsPtRep L γ g) :
    0 ≤ Gpt (Tz k r L.z) (Tz k r L.z') γ := by
  have h1 := Formalism.QuantumDeterminants.gNonneg k r L.z L.z' L.hz.1 L.hz'.1 L.hz.2 L.hz'.2 g h.1
  have h2 : Gf k r L.z L.z' g = Gpt (Tz k r L.z) (Tz k r L.z') γ := by
    unfold Gf Gpt Dmin leadMinor
    rw [h.2]
  rwa [h2] at h1
end Formalism.MainNotions.BesselShellMomentBounds
