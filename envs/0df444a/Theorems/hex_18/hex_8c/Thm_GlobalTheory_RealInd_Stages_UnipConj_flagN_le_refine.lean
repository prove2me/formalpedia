-- Prove2me | Theorems.hex_18.hex_8c.Thm_GlobalTheory_RealInd_Stages_UnipConj_flagN_le_refine
-- name    : GlobalTheory.RealInd.Stages.UnipConj.flagN_le_refine
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T07:07:31.29827+00:00
-- url     : https://prove2.me/theorems/188c2ec5-da01-578f-8c8e-fb83e222c4d5
-- title:
--   Unip Conj: flag N le refine
-- statement:
--   The Unip Conj construction uses the flag N le refine property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LeviConjugatesUnipotentRefined.lean#L60-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LeviConjugatesUnipotentRefined.lean#L60-L74

import Mathlib
import Definitions.hex_33.hex_82.Def_Formalism_PeriodIntegrals_DSInfCharCap
import Definitions.hex_59.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_PseudoCoefficientSeparation
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_8a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementB
import Definitions.hex_99.hex_4f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_LanglandsClassification
import Definitions.hex_d0.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RestrOfNotMem
import Definitions.hex_13.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LeviConjugatesUnipotentRefined
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.FlagMeas GlobalTheory.GKModule GlobalTheory.RealInd GlobalTheory.OpTrace
open GlobalTheory.SmoothGlob (lieSet)
open GlobalTheory.Dec (IsHaarSub HasInfChar UEquiv gelfVal)
open GlobalTheory.Orb (IsPseudoCoeff ujMat ujRep)
open scoped InnerProductSpace
open PI.DSInfCharCap (actU Egl)
open GlobalTheory.RealInd.Stages Finset GlobalTheory.FlagMeas Formalism.REAL
open GlobalTheory GlobalTheory.RealInd GlobalTheory.RealInd.Stages GlobalTheory.RealInd.Stages.UnipConj
variable {n : ℕ} {ε : Fin n → Bool}

theorem GlobalTheory.RealInd.Stages.UnipConj.flagN_le_refine {a b : ℕ} {W : Flag n a} {W' : Flag n b} (hW' : Monotone W')
    {β : Fin b → Fin a} {p : Fin (a + 1) → Fin (b + 1)} (hp : ∀ i, W' (p i) = W i)
    (hlast : W' (Fin.last b) = W (Fin.last a))
    (hβ : ∀ l i, β l = i ↔ p i.castSucc ≤ l.castSucc ∧ l.castSucc < p i.succ)
    (g : Formalism.REAL.UJ ε) (hg : g ∈ flagN ε W) : g ∈ flagN ε W' := by sorry
