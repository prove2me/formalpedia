-- Prove2me | solution 1 for Formalism.MainNotions.CrystallineLiftingInputs.truncatedSeriesData.wdiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T10:09:27.24613+00:00
-- url     : https://prove2.me/submissions/2d05df41-7fbb-4b62-a786-ded4ecdf5cf3

import Definitions.hex_b9.hex_da.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingInputs
import Definitions.hex_8f.hex_ef.Def_Formalism_SharpRestriction_LevelLetterCocycles_RelayGeneralCaseOfAdmissible
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Definitions.hex_38.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelClauseOfOpenTool
import Definitions.hex_71.hex_85.Def_Formalism_SharpRestriction_LevelLetterCocycles_CompleteOfPow
import Definitions.hex_70.hex_3d.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IntegerSpanGenerators
import Definitions.hex_3e.hex_62.Def_Formalism_SharpRestriction_LevelLetterCocycles_HermFlagUnipotentAnisotropicVectorSubMem
import Theorems.hex_be.hex_67.Thm_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData_Gd_ne
import Theorems.hex_81.hex_8b.Thm_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData_Gd_ord

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Classical
noncomputable section
open Classical
noncomputable section
open Classical
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.CrystallineLiftingInputs Formalism.MainNotions.CrystallineLiftingInputs.truncatedSeriesData
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates.Br Formalism.MainNotions.UnusedSlot80.Relay2 PowerSeries
variable {O : Type} [CommRing O] [IsLocalRing O]
variable [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
namespace Formalism.MainNotions.CrystallineLiftingInputs.truncatedSeriesData
theorem _root_.solution {l : ℕ} (hlm : ((l : ℕ) : O) ∈ IsLocalRing.maximalIdeal O) (M X : ℕ) (F : PowerSeries O) :
    ∃ (Q : PowerSeries O) (R : Polynomial O), F = Gd l M X * Q + (R : PowerSeries O) ∧
      R.degree < ((M + X : ℕ) : WithBot ℕ) := by
  have h := PowerSeries.isWeierstrassDivision_weierstrassDiv_weierstrassMod F (Gd_ne hlm M X)
  refine ⟨_, _, h.eq_mul_add, ?_⟩
  have := h.degree_lt
  rwa [Gd_ord hlm] at this
end Formalism.MainNotions.CrystallineLiftingInputs.truncatedSeriesData
