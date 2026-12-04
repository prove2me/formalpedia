-- Prove2me | Theorems.hex_1c.hex_82.Thm_GlobalTheory_IndTraceZero_IsSplit_commute
-- name    : GlobalTheory.IndTraceZero.IsSplit.commute
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T03:10:53.343777+00:00
-- url     : https://prove2.me/theorems/1c825f18-f142-5309-8cd6-fa48bdbbe490
-- title:
--   Is Split: commute
-- statement:
--   The Is Split construction uses the commute property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PseudocoefficientTraceVanishes.lean#L17-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PseudocoefficientTraceVanishes.lean#L17-L46

import Definitions.hex_59.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_PseudoCoefficientSeparation
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_8a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementB
import Definitions.hex_19.hex_81.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PseudocoefficientTraceVanishes
import Theorems.hex_ab.hex_e9.Thm_GlobalTheory_Orb_IsRegSS_commute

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
open GlobalTheory.HCChar GlobalTheory.Orb GlobalTheory.FlagLeviGroup
open GlobalTheory GlobalTheory.IndTraceZero
variable {n a : ℕ} {ε : Fin n → Bool} {j : Fin a → ℕ} {W : GlobalTheory.RealInd.Flag n a}

theorem GlobalTheory.IndTraceZero.IsSplit.commute (hW : IsIsoFlag ε j W) {x : Fin a → ℝ} {t g : UJ ε} (ht : IsSplit ε W x t)
    (hg : g ∈ flagM ε W) : g * t = t * g := by sorry
