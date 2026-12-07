-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.FR.fibreDim_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:30:08.897488+00:00
-- url     : https://prove2.me/submissions/521d2fdc-1bc3-435b-9e77-6d34da46e097

import Definitions.hex_e7.hex_7d.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowGat
import Definitions.hex_61.hex_48.Def_Formalism_SharpRestriction_InertJacobiLevels_ExtraNum
import Definitions.hex_46.hex_88.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_FibreRankGat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.FR
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.LevelValuationRings Formalism.MainNotions.G Formalism.FrobeniusOrbits Formalism.MainNotions.Inhab Formalism.BasicNotions.Examples₂.NZ
variable {R : Ranks} {Tau : Type} [Fintype Tau] (hc : Tau → HCParam R)
namespace Formalism.MainNotions.Gaps.FR
theorem _root_.solution : (fibreDim hc : ℝ) = ∏ ρ, Formalism.MainNotions.StandardLattice.dimV (fun i => (((hc ρ).u i : ℚ) : ℝ)) := by
  unfold fibreDim
  push_cast
  exact Finset.prod_congr rfl fun ρ _ => (dimV_hc (hc ρ)).choose_spec.2
end Formalism.MainNotions.Gaps.FR
