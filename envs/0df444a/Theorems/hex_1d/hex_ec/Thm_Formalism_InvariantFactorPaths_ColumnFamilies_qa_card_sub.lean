-- Prove2me | Theorems.hex_1d.hex_ec.Thm_Formalism_InvariantFactorPaths_ColumnFamilies_qa_card_sub
-- name    : Formalism.InvariantFactorPaths.ColumnFamilies.qa_card_sub
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T03:48:07.686564+00:00
-- url     : https://prove2.me/theorems/1decb8bb-5c14-4bdc-8957-7af2cfba39ed
-- title:
--   Column Families: qa card sub
-- statement:
--   The Column Families construction uses the qa card sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/ThetaLogCoordinates/DualWeylCoordinates/DualWeylProofs/QaRowStrictMono.lean#L133-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/ThetaLogCoordinates/DualWeylCoordinates/DualWeylProofs/QaRowStrictMono.lean#L133-L143

import Definitions.hex_f0.hex_18.Def_Formalism_ThetaLogCoordinates_DualWeylCoordinates_DefsMod
import Definitions.hex_30.hex_c2.Def_Formalism_GradedWeylDivisibility_StatementD
import Definitions.hex_b3.hex_01.Def_Lemmata_GeneralBFactSecondTer_Imports
import Definitions.hex_e5.hex_a8.Def_Formalism_ThetaLogCoordinates_DualWeylCoordinates_DualWeylProofs_QaRowStrictMono
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.InvariantFactorPaths Formalism.InvariantFactorPaths.ColumnFamilies

theorem Formalism.InvariantFactorPaths.ColumnFamilies.qa_card_sub {T : Finset ℤ} (P : ↥T → Prop) [DecidablePred P]
    [DecidablePred fun d => ∃ h : d ∈ T, P ⟨d, h⟩] :
    (univ.filter P).card = (T.filter fun d => ∃ h : d ∈ T, P ⟨d, h⟩).card := by sorry
