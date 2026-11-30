-- Prove2me | solution 1 for Formalism.MainNotions.StandardLattice.stdLat_ortho
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T07:20:07.39778+00:00
-- url     : https://prove2.me/submissions/6a42ed3e-2ff6-4a98-a882-a8b44d547155

import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_e4.hex_03.Def_Formalism_GL3MeanSquares_GenusMassVolumeResults
import Definitions.hex_31.hex_8f.Def_Formalism_GL3MeanSquares_GlobalBoundRefinementResults
import Definitions.hex_87.hex_76.Def_Formalism_HermitianLattices_FinalMass
import Definitions.hex_62.hex_ea.Def_Formalism_GL3MeanSquares_FinalB
import Definitions.hex_1d.hex_42.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_InclusionInjective
import Definitions.hex_ce.hex_a3.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Spaces
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Theorems.hex_ee.hex_6c.Thm_Formalism_MainNotions_StandardLattice_standard_form_eq_telescope_form
import Theorems.hex_aa.hex_12.Thm_Formalism_MainNotions_StandardLattice_standard_lattice_eq_telescope_lattice
import Theorems.hex_e1.hex_92.Thm_Formalism_HermitianLatticesTheory_massTelescope_ortho


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.StandardLattice
open NumberField Formalism.BasicNotions Finset
namespace Formalism.MainNotions.StandardLattice
theorem _root_.solution (K : Type) [Field K] [NumberField K] [StarRing K] (M : ℕ) :
    Formalism.HermitianLatticesTheory.IsOrthoLattice (stdForm K M) (stdLat K M) M := by
  rw [standard_form_eq_telescope_form, standard_lattice_eq_telescope_lattice]; exact Formalism.HermitianLatticesTheory.massTelescope_ortho K M
end Formalism.MainNotions.StandardLattice
