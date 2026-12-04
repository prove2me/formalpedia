-- Prove2me | Theorems.hex_35.hex_f5.Thm_GlobalTheory_T_bcris_regular_surjections_of_fontaine_theorem
-- name    : GlobalTheory.T.bcris_regular_surjections_of_fontaine_theorem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T22:45:02.540378+00:00
-- url     : https://prove2.me/theorems/35f5833d-ef61-5444-a219-ef67737cdd85
-- title:
--   T: bcris regular surjections of fontaine theorem
-- statement:
--   The T construction uses the bcris regular surjections of fontaine theorem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BcrisRegularSurjectionsOfFontaineTheoremStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BcrisRegularSurjectionsOfFontaineTheoremStatement.lean#L9-L10

import Mathlib
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BcrisRegularSurjectionsOfFontaineTheorem
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_53.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BcrisRegularSurjectionsOfFontaineTheoremStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.bcris_regular_surjections_of_fontaine_theorem : GlobalTheory.Published.FontaineBcris → ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P), LocTied l P AI → (∀ (K : FinExt l) (b : P.R.B), b ≠ 0 → (∀ g ∈ GK K, ∃ x : ℚ_[l], P.actQ g b = x • b) → IsUnit b) ∧ (∀ u : P.R.B, ∃ x, x - P.φB x = u) ∧ ∀ (K : FinExt l) (w : P.R.BdR), ∃ x : P.R.B, P.φB x = x ∧ P.ιB x - w ∈ (P.PD K).Fil 0 := by sorry
