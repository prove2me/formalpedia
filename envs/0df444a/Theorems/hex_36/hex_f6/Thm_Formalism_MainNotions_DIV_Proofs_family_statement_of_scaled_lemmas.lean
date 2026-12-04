-- Prove2me | Theorems.hex_36.hex_f6.Thm_Formalism_MainNotions_DIV_Proofs_family_statement_of_scaled_lemmas
-- name    : Formalism.MainNotions.DIV.Proofs.family_statement_of_scaled_lemmas
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T22:37:43.84578+00:00
-- url     : https://prove2.me/theorems/36f618b4-66da-522e-b763-4e42980d8fdf
-- title:
--   Proofs: family statement of scaled lemmas
-- statement:
--   The Proofs construction uses the family statement of scaled lemmas property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/SlopeExcess/FamilyStatementOfScaledLemmas.lean#L601-L604
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/SlopeExcess/FamilyStatementOfScaledLemmas.lean#L601-L604

import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_4e.hex_2e.Def_Formalism_SharpRestriction_Divisibility_ChainOperators_ClosedPartStatementHolds
import Definitions.hex_03.hex_d0.Def_Formalism_SharpRestriction_Divisibility_SlopeExcess_FamilyStatementOfScaledLemmas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.PrimeDegreeVariant
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Proofs
open Formalism.MainNotions

theorem Formalism.MainNotions.DIV.Proofs.family_statement_of_scaled_lemmas {ε : ℝ} (Fm : FamP ε) (YF : PrimeDegreeVariant.ProvF Fm) : PrimeDegreeVariant.FamilyPartBImplication Fm YF := by sorry
