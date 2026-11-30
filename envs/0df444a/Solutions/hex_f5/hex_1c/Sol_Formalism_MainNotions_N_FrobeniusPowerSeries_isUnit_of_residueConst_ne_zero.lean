-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.isUnit_of_residueConst_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T09:21:02.23252+00:00
-- url     : https://prove2.me/submissions/455b9d7f-9f9e-40c2-be94-5a76811b9415

import Definitions.hex_63.hex_13.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ExistsPhiBridge
import Definitions.hex_b9.hex_bf.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_IsUnitOfResidueConstNeZero
import Theorems.hex_fb.hex_e3.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_residueConst_apply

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
theorem _root_.solution {e : O⟦X⟧} (hκ : residueConst e ≠ 0) : IsUnit e := by
  rw [PowerSeries.isUnit_iff_constantCoeff]
  rw [residueConst_apply] at hκ
  by_contra h
  exact hκ ((IsLocalRing.residue_eq_zero_iff _).2 ((IsLocalRing.mem_maximalIdeal _).2 h))
end Formalism.MainNotions.N.FrobeniusPowerSeries
