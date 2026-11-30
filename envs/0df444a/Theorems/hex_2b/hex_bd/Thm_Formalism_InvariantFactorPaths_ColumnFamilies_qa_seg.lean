-- Prove2me | Theorems.hex_2b.hex_bd.Thm_Formalism_InvariantFactorPaths_ColumnFamilies_qa_seg
-- name    : Formalism.InvariantFactorPaths.ColumnFamilies.qa_seg
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T07:26:14.633033+00:00
-- url     : https://prove2.me/theorems/2bbd20b1-07bd-4abe-9f41-170a596d4a99
-- title:
--   Column Families: qa seg
-- statement:
--   The Column Families construction uses the qa seg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/ThetaLogCoordinates/DualWeylCoordinates/DualWeylProofs/QaRowStrictMono.lean#L40-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/ThetaLogCoordinates/DualWeylCoordinates/DualWeylProofs/QaRowStrictMono.lean#L40-L80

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

theorem Formalism.InvariantFactorPaths.ColumnFamilies.qa_seg (L U : ℤ) (Q : ℤ → Prop) [DecidablePred Q] (hQ : ∀ c, L < c → c + 1 ≤ U → Q (c + 1) → Q c)
    (c : ℤ) (hc : c ∈ Finset.Ioc L U) : Q c ↔ c - L ≤ ((Finset.Ioc L U).filter Q).card := by sorry
