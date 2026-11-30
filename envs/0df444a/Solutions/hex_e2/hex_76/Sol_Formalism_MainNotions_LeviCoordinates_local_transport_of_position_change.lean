-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.local_transport_of_position_change
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:47:35.333278+00:00
-- url     : https://prove2.me/submissions/bd905503-1c6f-4f5e-bc17-172f811cecad

import Definitions.hex_de.hex_94.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_ExistsTowerOfLocalSetting
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_51.hex_06.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_OrderedAtRanksOfPositionChange
import Theorems.hex_23.hex_c7.Thm_Formalism_MainNotions_LeviCoordinates_bessel_map_transport_sigma
import Theorems.hex_48.hex_eb.Thm_Formalism_MainNotions_LeviCoordinates_bessel_map_transport_pi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ContDiff
open Formalism.MainNotions.S Formalism.MainNotions.CayleySignature Formalism.BasicNotions
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace Formalism.MainNotions.LeviCoordinates
theorem _root_.solution (hD : DiscreteSeriesUniqueUpToUnitaryEquiv) (hC : HighestWeightUnique) (hP : PositionChange) : LocalTransport := by
  intro k r u v b hu hl hsome z c hz hT hc H _ _ _ σ hσ Vp _ _ _ π hπ
  obtain ⟨z0, c0, hz0, hT0, hc0, H0, i1, i2, i3, σ0, hσ0, Vp0, j1, j2, j3, π0, hπ0, B0, hB0, hO0, hne0⟩ := hsome
  obtain ⟨π1, hπ1, B1, hB1, hO1, hne1⟩ :=
    hP k r u v b hu hl z0 z c0 c hz0 hT0 hc0 hz hT hc ⟨hπ.choose, hπ.choose_spec.1⟩ H0 σ0 hσ0 Vp0 π0 hπ0 B0 _ hB0 hO0 hne0
  obtain ⟨U, hU⟩ := hD k r _ _ hl H0 σ0 hσ0 H σ hσ
  obtain ⟨hB2, hO2, hne2⟩ := bessel_map_transport_sigma σ0 σ U hU z _ π1 B1 _ hB1 hO1 hne1
  obtain ⟨A, hA⟩ := hC k r z u hz hT hu Vp0 π1 hπ1 Vp π hπ
  obtain ⟨hB3, hO3, hne3⟩ := bessel_map_transport_pi σ z _ π1 π A hA _ _ hB2 hO2 hne2
  exact ⟨_, hB3, hO3, hne3⟩
end Formalism.MainNotions.LeviCoordinates
