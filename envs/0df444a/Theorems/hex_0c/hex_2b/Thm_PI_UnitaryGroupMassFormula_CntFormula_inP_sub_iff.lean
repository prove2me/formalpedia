-- Prove2me | Theorems.hex_0c.hex_2b.Thm_PI_UnitaryGroupMassFormula_CntFormula_inP_sub_iff
-- name    : PI.UnitaryGroupMassFormula.CntFormula.inP_sub_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T15:30:47.10782+00:00
-- url     : https://prove2.me/theorems/0c2b1e15-2e67-5574-aa86-616335198269
-- title:
--   Cnt Formula: in P sub iff
-- statement:
--   The Cnt Formula construction uses the in P sub iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/MemSmulLatCoord.lean#L76-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/MemSmulLatCoord.lean#L76-L98

import Mathlib
import Definitions.hex_72.hex_95.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_DensGS
import Definitions.hex_ae.hex_36.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_DensGSDvr
import Definitions.hex_e4.hex_fd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_MemSmulLatCoord
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula
open NumberField Formalism.MainNotions.S
open Classical ValuativeRel
variable {F E : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [CommRing E] [Algebra F E]
  [TopologicalSpace E] [MeasurableSpace E] {M : Loc.Model F E}
  {V : Type} [AddCommGroup V] [Module E V]

theorem PI.UnitaryGroupMassFormula.CntFormula.inP_sub_iff [IsDiscreteValuationRing 𝒪[F]] {ϖ : 𝒪[F]} (hϖ : Irreducible ϖ) {u w : F}
    (hu : u ∈ 𝒪[F]) (hw : w ∈ 𝒪[F]) : InP ϖ (u - w) ↔ resF F u = resF F w := by sorry
