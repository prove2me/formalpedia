-- Prove2me | Theorems.hex_28.hex_a7.Thm_GlobalTheory_Decompl_coeff_actWCbHom
-- name    : GlobalTheory.Decompl.coeff_actWCbHom
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T15:04:39.02281+00:00
-- url     : https://prove2.me/theorems/28a7f711-aa26-5485-8c94-a95046f2db78
-- title:
--   Decompl: coeff act WCb Hom
-- statement:
--   The Decompl construction uses the coeff act WCb Hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CoeffZeroEqZeroIff.lean#L194-L196
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CoeffZeroEqZeroIff.lean#L194-L196

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_32.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsAlgClosedTiltFieldAndValuationRing
import Definitions.hex_eb.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffZeroEqZeroIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.Decompl
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.Decompl.coeff_actWCbHom {P : LocPrime l} (AI : LocAinf l P) (g : GQ l) (w : WCb l) (n : ℕ) :
    (AI.actWCbHom g w).coeff n = autCb l (AI.actT g) (w.coeff n) := by sorry
