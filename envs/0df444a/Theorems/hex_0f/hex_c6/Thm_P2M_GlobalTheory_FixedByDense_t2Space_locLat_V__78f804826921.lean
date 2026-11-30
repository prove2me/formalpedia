-- Prove2me | Theorems.hex_0f.hex_c6.Thm_P2M_GlobalTheory_FixedByDense_t2Space_locLat_V__78f804826921
-- name    : P2M_GlobalTheory_FixedByDense_t2Space_locLat_V__78f804826921
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:12:08.971125+00:00
-- url     : https://prove2.me/theorems/0fc6c156-eb23-5a0f-bfb6-a9ac105057e3
-- title:
--   P2 M Global Theory Fixed By Dense t2 Space loc Lat V  78f804826921: P2 M Global Theory Fixed By Dense t2 Space loc Lat V  78f804826921
-- statement:
--   The P2 M Global Theory Fixed By Dense t2 Space loc Lat V  78f804826921 construction uses the P2 M Global Theory Fixed By Dense t2 Space loc Lat V  78f804826921 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/InvariantsStatementHolds.lean#L64-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/InvariantsStatementHolds.lean#L64-L68

import Mathlib
import Definitions.hex_14.hex_27.Def_Formalism_SharpRestriction_LevelLetterCocycles_InvariantsGenerators
import Definitions.hex_af.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_InvariantsIsoOfGenerators
import Definitions.hex_c5.hex_da.Def_Formalism_SharpRestriction_LevelLetterCocycles_ZlWCbInjective
import Definitions.hex_4a.hex_3f.Def_Formalism_SharpRestriction_LevelLetterCocycles_NormLtOneIffToZMod
import Definitions.hex_5d.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InvariantsStatementHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FixedByDense
open Formalism.MainNotions Formalism.MainNotions.InvariantsGenerators Formalism.MainNotions.InvariantsGenerators.InvariantsFromGenerators
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.tableLineDegreeTwo Formalism.MainNotions.LocalSituation TensorProduct
variable {l : ℕ} [Fact l.Prime]
attribute [local instance] GlobalTheory.FixedByDense.contMulLL
attribute [local instance] GlobalTheory.FixedByDense.contAddLL

theorem P2M_GlobalTheory_FixedByDense_t2Space_locLat_V__78f804826921 {G : Type} [Group G] [TopologicalSpace G] (LL : FinExt l)
    (T : LocLat G ℚ_[l] ↥LL.1 ↥(OL LL)) : T2Space T.V := by sorry

alias «GlobalTheory».«FixedByDense».«t2Space_locLat_V'» := P2M_GlobalTheory_FixedByDense_t2Space_locLat_V__78f804826921
