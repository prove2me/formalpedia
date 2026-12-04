-- Prove2me | solution 1 for Formalism.IndefR.Fin.HCount.isUnit_det_of_GLint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T16:24:37.506315+00:00
-- url     : https://prove2.me/submissions/6bfc003e-ad18-4e0f-ad24-37678fdef868

import Mathlib
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_1b.hex_42.Def_Formalism_SatakeDualWeyl_Statement
import Definitions.hex_47.hex_92.Def_Formalism_SatakeDualWeyl_StatementE
import Definitions.hex_ea.hex_47.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapLoc
import Definitions.hex_75.hex_52.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_ExistsSmulOfMapResidueEqZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Module
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.HCount
variable {L : Type} [Field L] (O : Subring L)
variable [IsDiscreteValuationRing O]
namespace Formalism.IndefR.Fin.HCount
theorem _root_.solution {n : Type} [Fintype n] [DecidableEq n] {k : GL n L} (hk : k ∈ Formalism.UG.GLint n O) :
    ∃ u : O, IsUnit u ∧ (k : Matrix n n L).det = u := by
  obtain ⟨k', rfl⟩ := hk
  refine ⟨(k' : Matrix n n O).det, Matrix.isUnits_det_units k', ?_⟩
  change ((k' : Matrix n n O).map O.subtype).det = _
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
  rfl
end Formalism.IndefR.Fin.HCount
