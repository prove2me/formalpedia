-- Prove2me | Theorems.hex_1b.hex_44.Thm_GlobalTheory_Pst_stRegular
-- name    : GlobalTheory.Pst.stRegular
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T05:50:46.997478+00:00
-- url     : https://prove2.me/theorems/1b44d7ad-20af-5f6d-a1f7-4a2e17bf63d4
-- title:
--   Pst: st Regular
-- statement:
--   The Pst construction uses the st Regular property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/KummerNotFrac.lean#L138-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/KummerNotFrac.lean#L138-L170

import Mathlib
import Definitions.hex_88.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LMulBeta
import Definitions.hex_e1.hex_33.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TwistedShiftFixedRatioConstDomainStatement
import Definitions.hex_04.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsUnitOfStableLineStatement
import Definitions.hex_a9.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ClosEqZeroOfMulMemStatement
import Definitions.hex_1d.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KerPEqSpanBetaStatement
import Definitions.hex_61.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FilPEqSpanBetaDPowStatement
import Definitions.hex_8b.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AinfAdjoinBetaImageDivBetaPowStatement
import Definitions.hex_69.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_BetaImageDeRhamPlusDvdOfLAdicResiduesStatement
import Definitions.hex_12.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DivPowerEnvelopeMemAinfAdjoinBetaStatement
import Definitions.hex_80.hex_53.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AcrisMemBetaAdicClosureAinfAdjoinBetaStatement
import Definitions.hex_6d.hex_09.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LogPeriodCongruenceBdrStatement
import Definitions.hex_31.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsLogOnePlusKerThetaDeRhamPlusStatement
import Definitions.hex_0a.hex_19.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GaloisLogTeichmullerRatioEqAddKummerStatement
import Definitions.hex_9c.hex_27.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsKummerFracCoboundaryFullGaloisStatement
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_b5.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KummerNotFrac
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Polynomial GlobalTheory.Pst GlobalTheory.MemLoc GlobalTheory.Pst.StLat GlobalTheory.Pst.NoLog
open scoped Formalism.Per
open GlobalTheory GlobalTheory.Pst

theorem GlobalTheory.Pst.stRegular : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P), Nonempty (LocTied l P AI) →
    IsDomain (Bst P) ∧
    (∀ (K : FinExt l) (b b' : Bst P), b ≠ 0 →
      (∀ g : ↥(GK K), b * actSt P (g : GQ l) b' = actSt P (g : GQ l) b * b') →
      ∃ c : ↥(MaximalUnramifiedExtension l), (c : Om l) ∈ K.1 ∧ b' = algebraMap ↥(MaximalUnramifiedExtension l) (Bst P) c * b) ∧
    (∀ (K : FinExt l) (b : Bst P), b ≠ 0 →
      (∀ g : ↥(GK K), ∃ x : ℚ_[l], actSt P (g : GQ l) b = algebraMap ℚ_[l] (Bst P) x * b) → IsUnit b) := by sorry
