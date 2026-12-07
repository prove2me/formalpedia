-- Prove2me | Theorems.hex_10.hex_ec.Thm_GlobalTheory_BKGal_JumpDR_Horiz_xiVec_mem_MMl
-- name    : GlobalTheory.BKGal.JumpDR.Horiz.xiVec_mem_MMl
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T11:18:52.671068+00:00
-- url     : https://prove2.me/theorems/10ec46da-72aa-5297-9f18-07b84f7329a2
-- title:
--   Horiz: xi Vec mem MMl
-- statement:
--   The Horiz construction uses the xi Vec mem MMl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EzpowMulEzpowNeg.lean#L221-L224
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EzpowMulEzpowNeg.lean#L221-L224

import Mathlib
import Definitions.hex_33.hex_13.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ZAEqAlgebraMapPt
import Definitions.hex_99.hex_09.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinXiExtMemRigidTensorIff
import Definitions.hex_1b.hex_78.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinSectionTrivialisesInvertPrimeTensor
import Definitions.hex_37.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EzpowMulEzpowNeg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries Matrix GlobalTheory.BK GlobalTheory.BKGal.JumpDR
open GlobalTheory GlobalTheory.BKGal GlobalTheory.BKGal.JumpDR GlobalTheory.BKGal.JumpDR.Horiz
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K]
  {l e a : ℕ} [Fact l.Prime] [NormedAlgebra ℚ_[l] K] [NeZero e] [CompleteSpace K]
  {ι : Type} [Fintype ι] [DecidableEq ι]

theorem GlobalTheory.BKGal.JumpDR.Horiz.xiVec_mem_MMl [NeZero a] (P : PhiMod O K l e a ι) (k : Fin (Fintype.card ι)) :
    P.xi (dvec K a (idx ι k)) ∈ P.MMl := by sorry
