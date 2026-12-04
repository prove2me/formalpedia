-- Prove2me | Theorems.hex_36.hex_19.Thm_GlobalTheory_TripleGal_noInv_all_places
-- name    : GlobalTheory.TripleGal.noInv_all_places
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T20:42:43.693172+00:00
-- url     : https://prove2.me/theorems/361987de-bf5a-5f8e-afca-de6bf239b0d3
-- title:
--   Triple Gal: no Inv all places
-- statement:
--   The Triple Gal construction uses the no Inv all places property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GaloisHypothesesOfAttached.lean#L29-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GaloisHypothesesOfAttached.lean#L29-L41

import Mathlib
import Definitions.hex_ed.hex_89.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TripleAtt
import Definitions.hex_83.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_InjPrimeTo
import Definitions.hex_01.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_OffRange
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_35.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FirstAdmissibilityAtOfPartsStatement
import Definitions.hex_06.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_Adm8AtOfUnramifiedHeckeStatement
import Definitions.hex_3f.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobDualOfAttachedStatement
import Definitions.hex_23.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HkFrobOfAttachedStatement
import Definitions.hex_f3.hex_23.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HodgeOfAttachedStatement
import Definitions.hex_25.hex_14.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_JumpsGoodOfAttachedStatement
import Definitions.hex_8a.hex_84.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PureOfAttachedStatement
import Definitions.hex_80.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedOfAttachedStatement
import Definitions.hex_fa.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjDualCharpolyOfSplitFrobeniusDenseStatement
import Definitions.hex_57.hex_13.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjugateNegativeJumpCountOfGoodHodgeJumpsStatement
import Definitions.hex_85.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NoInvAtTypePrimesStatement
import Definitions.hex_9c.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NoDecompositionInvariantsAboveLOfNoHodgeJumpStatement
import Definitions.hex_f9.hex_30.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NoInvTateDualStatement
import Definitions.hex_71.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NoDecompositionInvariantsAuxiliaryPrimeStatement
import Definitions.hex_53.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NoHodgeJumpOfGoodJumpMultisetStatement
import Definitions.hex_bb.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NoInvAwayOfPureStatement
import Definitions.hex_86.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SelfDualLatticeOfConjDualCharpolyStatement
import Definitions.hex_73.hex_06.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisHypothesesOfAttached
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.TripleGal Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain Polynomial
open GlobalTheory GlobalTheory.TripleGal

theorem GlobalTheory.TripleGal.noInv_all_places (D : D7) (bkP : BlochKatoReduction.BK D) (i : D.ntw.Tw) (s : D.ntw.Sig i)
    (hT : ∃ AI, Nonempty (LocTied (D.ntw.l i) (D.loc (D.ntw.l i)) AI)) (h2 : ValuationStabilityAtRing D.ntw i s)
    (hA : TripleAtt D.naut bkP i s) (hJ : NoJump bkP i s) (v : HeightOneSpectrum (𝓞 D.host.E)) :
    NoInv i (Tmat i s) v ∧ NoInv i (Tdual i s) v := by sorry
