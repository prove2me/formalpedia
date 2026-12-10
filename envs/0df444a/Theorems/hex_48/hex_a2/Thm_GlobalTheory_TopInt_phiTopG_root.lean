-- Prove2me | Theorems.hex_48.hex_a2.Thm_GlobalTheory_TopInt_phiTopG_root
-- name    : GlobalTheory.TopInt.phiTopG_root
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T12:38:40.292199+00:00
-- url     : https://prove2.me/theorems/48a29c66-e96e-5310-b310-f45cff494b39
-- title:
--   Top Int: phi Top G root
-- statement:
--   The Top Int construction uses the phi Top G root property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LastStepKernelDataIntegralAwayFromLevels.lean#L15-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LastStepKernelDataIntegralAwayFromLevels.lean#L15-L22

import Mathlib
import Definitions.hex_42.hex_1c.Def_Formalism_LocalToGlobal_KernelLattices_TopPin
import Definitions.hex_f5.hex_3b.Def_Formalism_LocalToGlobal_KernelLattices_FirstKernelLawReading
import Definitions.hex_d5.hex_7f.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PeriodLatticeFinitelyGenerated
import Definitions.hex_e8.hex_66.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NatCastMemOfPrimeDvdAbsNorm
import Definitions.hex_79.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChainLocalDataIntegralOffLevels
import Definitions.hex_b5.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LastStepDataIntegralAwayFromLevels
import Definitions.hex_fe.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LastStepKernelDataIntegralAwayFromLevels
import Theorems.hex_c5.hex_a4.Thm_GlobalTheory_CplTwoInt_ftY_intOff
import Theorems.hex_13.hex_a7.Thm_GlobalTheory_CplTwoInt_intOff_prod
import Theorems.hex_bf.hex_0d.Thm_GlobalTheory_CplTwoInt_repY_mem
import Theorems.hex_f5.hex_10.Thm_GlobalTheory_CplTwoInt_smul_symm_mem
import Theorems.hex_27.hex_74.Thm_GlobalTheory_PhiRootVal_phiGS_root
import Theorems.hex_18.hex_7b.Thm_GlobalTheory_PhiRootVal_phiG_root
import Theorems.hex_3a.hex_e3.Thm_GlobalTheory_PhiRootVal_phiQ_root
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Formalism.L2.Col Formalism.HermitianLatticesTheory Formalism.L2.DIV Classical
open GlobalTheory GlobalTheory.TopInt
open GlobalTheory.PhiRootVal (RootOrZero phiGS_root phiG_root phiQ_root)
open GlobalTheory.CplTwoInt (intOff_prod ftY_intOff smul_symm_mem repY_mem)

theorem GlobalTheory.TopInt.phiTopG_root {X : Fields} {Pr : Primes X} {R : Ranks} (Ch : Chars X Pr R.m) {S : Set ℕ}
    (mu : Tup X.F X.E X.K S) (sharp : Bool) (i j n : ℕ) (P : HeightOneSpectrum (𝓞 X.E)) (x) :
    RootOrZero (PhiTopG (R := R) Ch mu sharp i j n P x) := by sorry
