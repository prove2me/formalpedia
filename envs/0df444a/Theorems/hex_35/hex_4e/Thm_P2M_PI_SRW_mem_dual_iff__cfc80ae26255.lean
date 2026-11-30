-- Prove2me | Theorems.hex_35.hex_4e.Thm_P2M_PI_SRW_mem_dual_iff__cfc80ae26255
-- name    : P2M_PI_SRW_mem_dual_iff__cfc80ae26255
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T14:04:28.259807+00:00
-- url     : https://prove2.me/theorems/354eb7c8-1c83-5385-815f-54a097805c4c
-- title:
--   P2 M PI SRW mem dual iff  cfc80ae26255: P2 M PI SRW mem dual iff  cfc80ae26255
-- statement:
--   The P2 M PI SRW mem dual iff  cfc80ae26255 construction uses the P2 M PI SRW mem dual iff  cfc80ae26255 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SesquilinearRowSplitting/SecondDualReduction.lean#L12-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SesquilinearRowSplitting/SecondDualReduction.lean#L12-L14

import Mathlib
import Definitions.hex_e0.hex_92.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SesquilinearRowSplitting_CoreStepOf
import Definitions.hex_89.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SesquilinearRowSplitting_SecondDualReduction
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open PI PI.SRW
variable {E : Type} [Field E] [NumberField E] [StarRing E] (S : HSpace E)

theorem P2M_PI_SRW_mem_dual_iff__cfc80ae26255 (Λ : Submodule (𝓞 E) S.V) (x : S.V) :
    x ∈ Formalism.HermitianLatticesTheory.dual S.hT Λ ↔ ∀ y ∈ Λ, ∃ o : 𝓞 E, algebraMap (𝓞 E) E o = S.hT y x := by sorry

alias «PI».«SRW».«mem_dual_iff'» := P2M_PI_SRW_mem_dual_iff__cfc80ae26255
