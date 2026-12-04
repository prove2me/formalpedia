-- Prove2me | Theorems.hex_29.hex_3d.Thm_CompanionTheory_PRW_ACWD_finExt_isClosed
-- name    : CompanionTheory.PRW.ACWD.finExt_isClosed
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T06:16:47.612645+00:00
-- url     : https://prove2.me/theorems/293da1a0-243c-55cc-ad7b-54efb3a8e5b1
-- title:
--   ACWD: fin Ext is Closed
-- statement:
--   The ACWD construction uses the fin Ext is Closed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/PadicUnitaryWeights/CrystallineUnitParts/FinExtIsClosed.lean#L13-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/PadicUnitaryWeights/CrystallineUnitParts/FinExtIsClosed.lean#L13-L15

import Mathlib
import Definitions.hex_24.hex_48.Def_CompanionTheory_AutomorphicTheory_PadicUnitaryWeights_CrystallineUnitParts_UnitPart
import Definitions.hex_83.hex_f7.Def_CompanionTheory_AutomorphicTheory_PadicUnitaryWeights_CrystallineUnitParts_FinExtIsClosed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host Formalism.BasicNotions Formalism.BasicNotions.Loc
open GlobalTheory.HeckeGal Polynomial
open CompanionTheory CompanionTheory.PRW CompanionTheory.PRW.ACWD
variable {E : Type} [Field E] [NumberField E] {l : ℕ} [Fact l.Prime]

theorem CompanionTheory.PRW.ACWD.finExt_isClosed (L : FinExt l) : IsClosed (L.1 : Set (Qbar l)) := by sorry
