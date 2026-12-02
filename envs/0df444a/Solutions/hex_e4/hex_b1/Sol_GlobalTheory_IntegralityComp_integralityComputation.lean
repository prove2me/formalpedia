-- Prove2me | solution 1 for GlobalTheory.IntegralityComp.integralityComputation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T18:07:05.072297+00:00
-- url     : https://prove2.me/submissions/3204b383-0804-4a3c-aed0-af59f1491818

import Mathlib
import Definitions.hex_93.hex_3a.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ImagePolynomialAction
import Definitions.hex_bb.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilRingEqIntegralAddEisensteinFiltrationStatement
import Definitions.hex_6c.hex_40.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemEisensteinFiltrationEqEisensteinPowMulDiscStatement
import Definitions.hex_51.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinIntegralityComputation
import Theorems.hex_04.hex_cf.Thm_GlobalTheory_IntegralityComp_MM_eq_L_add_FilMM
import Theorems.hex_2c.hex_88.Thm_GlobalTheory_IntegralityComp_Ezpow_smul_FilMM_mem
import Theorems.hex_96.hex_77.Thm_GlobalTheory_IntegralityComp_E_pow_smul_EN_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.BK Matrix
noncomputable section
namespace GlobalTheory.IntegralityComp
theorem _root_.solution : ∀ (O K : Type) [CommRing O] [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [Algebra O K] [IsUnitBall O K] (l e a : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] [Fact l.Prime] [NormedAlgebra ℚ_[l] K] [NeZero e] [NeZero a] [TameDescentExponentData K l e a] (η H : ℕ) (D : BKDat O K l e a ι η H), η < H → 10 * H + 2 ≤ l → GlobalTheory.IndefiniteRowSideFullHecke.ImagePolynomialAction.IntegralityComputation D := by
  intro O K _ _ _ _ _ _ l e a ι _ _ _ _ _ _ _ η H D hηH hl
  exact ⟨fun m hm => GlobalTheory.IntegralityComp.MM_eq_L_add_FilMM D.toPhiMod (by omega) hm,
    fun f hf => GlobalTheory.IntegralityComp.Ezpow_smul_FilMM_mem D hηH hf,
    fun y hy => GlobalTheory.IntegralityComp.E_pow_smul_EN_mem D hηH hl hy⟩
end GlobalTheory.IntegralityComp
