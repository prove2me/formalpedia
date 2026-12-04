-- Prove2me | Theorems.hex_1f.hex_f8.Thm_GlobalTheory_InvariantLift_zpow_mul_mem
-- name    : GlobalTheory.InvariantLift.zpow_mul_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T20:58:58.40065+00:00
-- url     : https://prove2.me/theorems/1ff8456f-7bab-512e-bbe5-5735edf9623a
-- title:
--   Invariant Lift: zpow mul mem
-- statement:
--   The Invariant Lift construction uses the zpow mul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/XiQuotientInvariantsLiftRationally.lean#L308-L322
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/XiQuotientInvariantsLiftRationally.lean#L308-L322

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_fb.hex_08.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamFilQuotientXiPowerAinf
import Definitions.hex_0a.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyThetaOnBdRPlusPeriodData
import Definitions.hex_cb.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankCyclotomicExtAndCyclotomicCharSurjective
import Definitions.hex_29.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharacterPadicBasicProperties
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_aa.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_XiQuotientInvariantsLiftRationally
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.InvariantLift
open TensorProduct Module
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation
open scoped Formalism.Per
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l} (AI : LocAinf l P)
variable (u : (P.R.BdR)ˣ)
variable (hu : (u : P.R.BdR) = iD AI AI.ξ)
include hu

theorem GlobalTheory.InvariantLift.zpow_mul_mem (J : ThetaL P AI) (w : P.R.BdR) (hw : w ∈ (P.PD (botExt l)).Fil 0)
    (ht : P.ιB P.tB = P.ιB (AI.ιA AI.ξ) * w) (a : ℤ) : ∀ (c : ℤ) (x : P.R.BdR),
    ((u ^ a : (P.R.BdR)ˣ) : P.R.BdR) * x ∈ (P.PD (botExt l)).Fil (c + a) ↔
      x ∈ (P.PD (botExt l)).Fil c := by sorry
