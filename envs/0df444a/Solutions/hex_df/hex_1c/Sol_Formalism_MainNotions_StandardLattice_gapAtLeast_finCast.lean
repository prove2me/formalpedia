-- Prove2me | solution 1 for Formalism.MainNotions.StandardLattice.gapAtLeast_finCast
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T09:32:47.318947+00:00
-- url     : https://prove2.me/submissions/44034c05-d553-4c80-a074-17efcbe1a344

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
open Formalism.MainNotions.S MeasureTheory
open scoped InnerProductSpace
namespace Formalism.MainNotions.StandardLattice
theorem _root_.solution {n n' : ℕ} (h : n = n') (s : Fin n' → Bool) (x : Fin n' → ℝ) (g : ℝ) (hx : GapAtLeast s x g) :
    Formalism.QuantumDeterminants.GapAtLeast (fun i => s (Fin.cast h i)) (fun i => x (Fin.cast h i)) g := by
  subst h
  exact hx
end Formalism.MainNotions.StandardLattice
