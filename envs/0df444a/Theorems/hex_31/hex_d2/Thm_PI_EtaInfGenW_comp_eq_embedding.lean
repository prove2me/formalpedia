-- Prove2me | Theorems.hex_31.hex_d2.Thm_PI_EtaInfGenW_comp_eq_embedding
-- name    : PI.EtaInfGenW.comp_eq_embedding
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T22:55:31.894983+00:00
-- url     : https://prove2.me/theorems/31d2b4ea-a863-4466-9dc9-17786b577b56
-- title:
--   Eta Inf Gen W: comp eq embedding
-- statement:
--   The Eta Inf Gen W construction uses the comp eq embedding property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/InfiniteEtaGenerators/CompEqEmbedding.lean#L11-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/InfiniteEtaGenerators/CompEqEmbedding.lean#L11-L17

import Definitions.hex_63.hex_7b.Def_Formalism_PeriodIntegrals_EtaInfGen
import Definitions.hex_ee.hex_f8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InfiniteEtaGenerators_CompEqEmbedding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.L2.Host
open PI PI.EtaInfGenW
variable {L : Type} [Field L] [NumberField L] {F : Type} [Field F] [NumberField F] [Algebra F L]

theorem PI.EtaInfGenW.comp_eq_embedding (φ : L →+* ℂ) (w : InfinitePlace F) (hw : w.IsReal)
    (h : (InfinitePlace.mk φ).comap (algebraMap F L) = w) :
    φ.comp (algebraMap F L) = w.embedding := by sorry
