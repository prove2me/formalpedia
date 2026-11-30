-- Prove2me | Theorems.hex_0e.hex_72.Thm_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData_HM_coeff
-- name    : Formalism.MainNotions.CrystallineLiftingInputs.truncatedSeriesData.HM_coeff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T09:50:09.254195+00:00
-- url     : https://prove2.me/theorems/0e724b6f-f058-56f5-864f-17f0068dd90c
-- title:
--   truncated Series Data: HM coeff
-- statement:
--   The truncated Series Data construction uses the HM coeff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/HermFlagUnipotentAnisotropicVectorSubMem.lean#L1153-L1163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/HermFlagUnipotentAnisotropicVectorSubMem.lean#L1153-L1163

import Definitions.hex_b9.hex_da.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingInputs
import Definitions.hex_8f.hex_ef.Def_Formalism_SharpRestriction_LevelLetterCocycles_RelayGeneralCaseOfAdmissible
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Definitions.hex_38.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelClauseOfOpenTool
import Definitions.hex_71.hex_85.Def_Formalism_SharpRestriction_LevelLetterCocycles_CompleteOfPow
import Definitions.hex_70.hex_3d.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IntegerSpanGenerators
import Definitions.hex_3e.hex_62.Def_Formalism_SharpRestriction_LevelLetterCocycles_HermFlagUnipotentAnisotropicVectorSubMem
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
open Classical
noncomputable section
open Classical
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.CrystallineLiftingInputs Formalism.MainNotions.CrystallineLiftingInputs.truncatedSeriesData
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates.Br Formalism.MainNotions.UnusedSlot80.Relay2

theorem Formalism.MainNotions.CrystallineLiftingInputs.truncatedSeriesData.HM_coeff {LL : Type} [Field LL] {d : ℕ} (sol : Fin d → ℕ → Fin d → LL)
    (h : HM sol * (HM sol)⁻¹ = 1) (N : ℕ) (m' m : Fin d) :
    ∑ k, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal N, sol k p.1 m' * PowerSeries.coeff p.2 ((HM sol)⁻¹ k m) =
      if N = 0 ∧ m' = m then 1 else 0 := by sorry
