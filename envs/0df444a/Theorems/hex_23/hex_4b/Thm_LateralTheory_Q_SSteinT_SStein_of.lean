-- Prove2me | Theorems.hex_23.hex_4b.Thm_LateralTheory_Q_SSteinT_SStein_of
-- name    : LateralTheory.Q.SSteinT.SStein_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T15:44:41.885522+00:00
-- url     : https://prove2.me/theorems/234b7452-d77b-4b1c-9405-55e87c3a51a1
-- title:
--   SStein T: SStein of
-- statement:
--   The SStein T construction uses the SStein of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CyclotomicDiscriminants/SSteinTPf.lean#L203-L228
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CyclotomicDiscriminants/SSteinTPf.lean#L203-L228

import Definitions.hex_e1.hex_f1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_LemmaKOfSteps
import Definitions.hex_6f.hex_fb.Def_Development_EtaleCohomology_CyclotomicDiscriminants_SSteinTPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain FractionalIdeal Matrix
open scoped nonZeroDivisors
open LateralTheory LateralTheory.Q LateralTheory.Q.SSteinT
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
variable {R : Type} [CommRing R] [IsDedekindDomain R] {K : Type} [Field K] [Algebra R K] [IsFractionRing R K]
variable {J : Type} [Fintype J] [DecidableEq J]
open UpperTheory.V.ZK

theorem LateralTheory.Q.SSteinT.SStein_of : UpperTheory.V.ZK.SStein := by sorry
