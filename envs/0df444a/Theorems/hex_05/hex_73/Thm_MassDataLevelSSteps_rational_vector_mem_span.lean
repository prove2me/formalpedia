-- Prove2me | Theorems.hex_05.hex_73.Thm_MassDataLevelSSteps_rational_vector_mem_span
-- name    : MassDataLevelSSteps.rational_vector_mem_span
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T14:57:07.738052+00:00
-- url     : https://prove2.me/theorems/057342da-8316-5e3b-bd52-c991e9c6b8db
-- title:
--   Mass Data Level SSteps: rational vector mem span
-- statement:
--   The Mass Data Level SSteps construction uses the rational vector mem span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LevelStructures/StabilizerPreservesComplement.lean#L26-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LevelStructures/StabilizerPreservesComplement.lean#L26-L48

import Mathlib
import Definitions.hex_dd.hex_0b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_LeviInt
import Definitions.hex_8c.hex_c5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_StabilizerPreservesComplement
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

theorem MassDataLevelSSteps.rational_vector_mem_span {r : ℕ} (Y : Fin r → Fin n → E) (x : Fin n → E)
    (hx : x ∈ Submodule.span E (Set.range Y)) : ratV (F := F) R x ∈ spanR (F := F) R Y Set.univ := by sorry
