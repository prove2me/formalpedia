-- Prove2me | Theorems.hex_1b.hex_66.Thm_GlobalTheory_InducedSectionsSpanStatement_GK_index_eq_finrank
-- name    : GlobalTheory.InducedSectionsSpanStatement.GK_index_eq_finrank
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T21:16:41.812798+00:00
-- url     : https://prove2.me/theorems/1b66d91b-c96b-54e0-818a-464b1fe78802
-- title:
--   Induced Sections Span Statement: GK index eq finrank
-- statement:
--   The Induced Sections Span Statement construction uses the GK index eq finrank property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RestrictionCorestrictionH1f.lean#L193-L195
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RestrictionCorestrictionH1f.lean#L193-L195

import Mathlib
import Definitions.hex_5f.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LiftingTheory
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_43.hex_ff.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__RationalDualityOfAllCoefficients_8c9efc4f333ec483
import Definitions.hex_83.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TransferCocycleFormula
import Definitions.hex_5d.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TransferContinuousOfContinuousOn
import Definitions.hex_b3.hex_31.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RestrictionCorestrictionH1f
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.InducedSectionsSpanStatement
open Formalism.BasicNotions.Loc

theorem GlobalTheory.InducedSectionsSpanStatement.GK_index_eq_finrank {l : ℕ} [Fact l.Prime] (K : FinExt l) :
    (GK K).index = Module.finrank ℚ_[l] ↥K.1 := by sorry
