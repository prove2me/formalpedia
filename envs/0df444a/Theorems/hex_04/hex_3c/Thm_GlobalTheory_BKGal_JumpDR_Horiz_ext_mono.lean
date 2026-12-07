-- Prove2me | Theorems.hex_04.hex_3c.Thm_GlobalTheory_BKGal_JumpDR_Horiz_ext_mono
-- name    : GlobalTheory.BKGal.JumpDR.Horiz.ext_mono
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T11:18:53.03452+00:00
-- url     : https://prove2.me/theorems/043cc328-82e6-5519-8764-2800a9c7d92e
-- title:
--   Horiz: ext mono
-- statement:
--   The Horiz construction uses the ext mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EzpowMulEzpowNeg.lean#L157-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EzpowMulEzpowNeg.lean#L157-L164

import Mathlib
import Definitions.hex_33.hex_13.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ZAEqAlgebraMapPt
import Definitions.hex_99.hex_09.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinXiExtMemRigidTensorIff
import Definitions.hex_1b.hex_78.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinSectionTrivialisesInvertPrimeTensor
import Definitions.hex_37.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EzpowMulEzpowNeg
import Theorems.hex_06.hex_d3.Thm_GlobalTheory_BK_PhiMod_ext_mono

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

theorem GlobalTheory.BKGal.JumpDR.Horiz.ext_mono (P : PhiMod O K l e a ι) {B B' : Subalgebra O K⟦X⟧} (h : B ≤ B') {y : Vec K a ι}
    (hy : y ∈ P.ext B) : y ∈ P.ext B' := by sorry
