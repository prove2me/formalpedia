-- Prove2me | Theorems.hex_31.hex_ab.Thm_PI_UnitaryGroupMassFormula_BetaModX_localization_mono
-- name    : PI.UnitaryGroupMassFormula.BetaModX.localization_mono
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T15:31:49.825326+00:00
-- url     : https://prove2.me/theorems/31ab1526-1c3b-4ed2-8880-a6b9b99b5afa
-- title:
--   Beta Mod X: localization mono
-- statement:
--   The Beta Mod X construction uses the localization mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BetaModuloX/LatticeSubOrthogonalHolds.lean#L21-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BetaModuloX/LatticeSubOrthogonalHolds.lean#L21-L26

import Mathlib
import Definitions.hex_22.hex_a6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaModuloX_Skeleton
import Definitions.hex_32.hex_07.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaModuloX_LatticeSubOrthogonalHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef IsDedekindDomain
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.BetaModX
variable {E : Type} [Field E] [NumberField E] {V : Type} [AddCommGroup V] [Module (𝓞 E) V]

theorem PI.UnitaryGroupMassFormula.BetaModX.localization_mono (p : Ideal (𝓞 E)) [p.IsPrime] {L L' : Submodule (𝓞 E) V} (h : L ≤ L') :
    Formalism.HermitianLatticesTheory.localization₂ p L ≤ Formalism.HermitianLatticesTheory.localization₂ p L' := by sorry
