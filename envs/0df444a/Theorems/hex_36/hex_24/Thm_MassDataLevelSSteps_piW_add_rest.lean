-- Prove2me | Theorems.hex_36.hex_24.Thm_MassDataLevelSSteps_piW_add_rest
-- name    : MassDataLevelSSteps.piW_add_rest
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T12:50:35.505057+00:00
-- url     : https://prove2.me/theorems/3624af79-f075-5fa5-bb27-62ca6dd64cc1
-- title:
--   Mass Data Level SSteps: pi W add rest
-- statement:
--   The Mass Data Level SSteps construction uses the pi W add rest property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LevelStructures/LeviComp.lean#L60-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LevelStructures/LeviComp.lean#L60-L62

import Mathlib
import Definitions.hex_ff.hex_e4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_LeviRat
import Definitions.hex_ca.hex_2d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_LeviComp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataLevelSSteps
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.TypedSets MeasureTheory NumberField
  IsDedekindDomain Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge
open scoped TensorProduct
variable {F E : Type} [Field F] [Field E] [Algebra F E] {R : Type} [CommRing R] [Algebra F R]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E}
variable {r : ℕ} (P : Frame E n r) (c : R ⊗[F] E)

theorem MassDataLevelSSteps.piW_add_rest (v : Fin n → R ⊗[F] E) :
    piW (σ := σ) (J := J) P c v + piRest (σ := σ) (J := J) P c v = v := by sorry
