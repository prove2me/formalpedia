-- Prove2me | Theorems.hex_2f.hex_62.Thm_GlobalTheory_PerfdCompletion_dvd_of_dvd_pow
-- name    : GlobalTheory.PerfdCompletion.dvd_of_dvd_pow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T22:38:26.787981+00:00
-- url     : https://prove2.me/theorems/2f62129f-9a62-5015-a30b-998e6fe1d45f
-- title:
--   Perfd Completion: dvd of dvd pow
-- statement:
--   The Perfd Completion construction uses the dvd of dvd pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCycPerfd.lean#L38-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCycPerfd.lean#L38-L52

import Mathlib
import Definitions.hex_11.hex_17.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PrismaticDieudonnePerfd_e5b6444a9195bfaf
import Definitions.hex_0c.hex_90.Def_ReciprocityTheory_DualLattices_ExistsPrimitiveRoot
import Definitions.hex_ff.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormalizedValuationPrimitiveRootPrimePowSubOne
import Definitions.hex_34.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdicCompletionQuotientKerEqStatement
import Definitions.hex_a0.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSMulRegularAdicCompletionStatement
import Definitions.hex_75.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PerfectoidTowerSurjectiveStatement
import Definitions.hex_81.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TiltUntiltDividesPowStatement
import Definitions.hex_26.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerFontaineThetaEqSpanOfDistinguishedStatement
import Definitions.hex_13.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantCoeffXiEqRootSubOnePowStatement
import Definitions.hex_90.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCycPerfd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Ideal WittVector
open GlobalTheory GlobalTheory.PerfdCompletion

theorem GlobalTheory.PerfdCompletion.dvd_of_dvd_pow {A : Type} (K : Type) [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [Field K]
    [Algebra A K] [IsFractionRing A K] {a π x : A} {m : ℕ} (hm : 0 < m) (hπ : π ^ m = a) (h0 : π ≠ 0)
    (h : a ∣ x ^ m) : π ∣ x := by sorry
