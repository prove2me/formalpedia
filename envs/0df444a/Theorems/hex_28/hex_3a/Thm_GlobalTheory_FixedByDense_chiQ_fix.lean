-- Prove2me | Theorems.hex_28.hex_3a.Thm_GlobalTheory_FixedByDense_chiQ_fix
-- name    : GlobalTheory.FixedByDense.chiQ_fix
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T23:15:51.939712+00:00
-- url     : https://prove2.me/theorems/283a03b1-ea04-540b-8dc0-2e81532dada0
-- title:
--   Fixed By Dense: chi Q fix
-- statement:
--   The Fixed By Dense construction uses the chi Q fix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/InvariantsStatementHolds.lean#L102-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/InvariantsStatementHolds.lean#L102-L134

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
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.tableLineDegreeTwo Formalism.MainNotions.LocalSituation Topology Filter
variable {l : ℕ} [hl : Fact l.Prime]

theorem GlobalTheory.FixedByDense.chiQ_fix (P : LocPrime l) (h : GQ l) (m : ℕ) (hm : 1 ≤ m) (hζ : h (P.ζQ m) = P.ζQ m) :
    ‖(P.χQ h : ℚ_[l]) - 1‖ ≤ (l : ℝ) ^ (-(m : ℤ)) := by sorry
