-- Prove2me | solution 1 for PositivityTheory.Rg.Cz.J.coord_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T06:49:22.719222+00:00
-- url     : https://prove2.me/submissions/98f5d005-7599-4e75-8853-77059561db8f

import Definitions.hex_be.hex_ab.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_TensorRelationsGL_ClozelCohomologicalOf
import Definitions.hex_ed.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_CompactUnitaryGroups_IsCompactUnitaryGroup

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.GKCoh GlobalTheory.WigAlg Formalism.REAL
open scoped Classical
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Cz PositivityTheory.Rg.Cz.J
namespace PositivityTheory.Rg.Cz.J
theorem _root_.solution {E : Type} [Field E] (τ : E →+* ℂ) (c : Cinf E) :
    coord τ c = if (InfinitePlace.mk τ).embedding = τ then c (InfinitePlace.mk τ)
      else starRingEnd ℂ (c (InfinitePlace.mk τ)) := by
  delta GlobalTheory.CuspRep.coord
  split_ifs <;> rfl
end PositivityTheory.Rg.Cz.J
