-- Prove2me | Theorems.hex_3e.hex_91.Thm_GlobalTheory_T_isotypicValuationAtRing_of_unrRho_hodgeL_noInv_negCount
-- name    : GlobalTheory.T.isotypicValuationAtRing_of_unrRho_hodgeL_noInv_negCount
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T02:41:33.92251+00:00
-- url     : https://prove2.me/theorems/3e91a75d-9d81-5bb1-8a58-0f296a2a0bd3
-- title:
--   T: isotypic Valuation At Ring of unr Rho hodge L no Inv neg Count
-- statement:
--   The T construction uses the isotypic Valuation At Ring of unr Rho hodge L no Inv neg Count property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FirstAdmissibilityAtOfPartsStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FirstAdmissibilityAtOfPartsStatement.lean#L10-L11

import Mathlib
import Definitions.hex_ad.hex_23.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FirstAdmissibilityAtOfParts
import Definitions.hex_ed.hex_89.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TripleAtt
import Definitions.hex_83.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_InjPrimeTo
import Definitions.hex_01.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_OffRange
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_35.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FirstAdmissibilityAtOfPartsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.TripleGal Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain Polynomial
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isotypicValuationAtRing_of_unrRho_hodgeL_noInv_negCount : ∀ (D : D7) (bkP : BlochKatoReduction.BK D) (i : D.ntw.Tw) (s : D.ntw.Sig i), UnrRho i s → HodgeL bkP i s → (∀ v, NoInv i (Tmat i s) v ∧ NoInv i (Tdual i s) v) → NegCount bkP i s → IsotypicValuationAtRing bkP i s := by sorry
