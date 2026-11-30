-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.residueConst_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T03:56:03.282547+00:00
-- url     : https://prove2.me/submissions/47d6a4af-6fd3-4afa-b87e-88f7a497cff8

import Definitions.hex_63.hex_13.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ExistsPhiBridge
import Definitions.hex_b9.hex_bf.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_IsUnitOfResidueConstNeZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup PowerSeries
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (IsLocalRing.maximalIdeal O) O] {l : ℕ} [Fact l.Prime]
namespace Formalism.MainNotions.N.FrobeniusPowerSeries
theorem _root_.solution (f : O⟦X⟧) :
    residueConst f = IsLocalRing.residue O (PowerSeries.constantCoeff f) := rfl
end Formalism.MainNotions.N.FrobeniusPowerSeries
