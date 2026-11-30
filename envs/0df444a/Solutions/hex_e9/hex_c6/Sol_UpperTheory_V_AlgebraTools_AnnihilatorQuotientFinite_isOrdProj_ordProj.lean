-- Prove2me | solution 1 for UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite.isOrdProj_ordProj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T00:20:28.36793+00:00
-- url     : https://prove2.me/submissions/a49253c3-52d6-4b90-960d-81cacedb8239

import Mathlib
import Definitions.hex_06.hex_8c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HidaCompleteRings_IsOrdProjZeroOfIsNilpotent

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory UpperTheory.V UpperTheory.V.AlgebraTools UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite
variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
namespace UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite
theorem _root_.solution {I : Ideal R} {U : Module.End R M} (h : ∃ e, IsOrdProj I U e) :
    IsOrdProj I U (ordProj I U) := by
  unfold ordProj
  rw [dif_pos h]
  exact h.choose_spec
end UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite
