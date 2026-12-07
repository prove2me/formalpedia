-- Prove2me | solution 1 for GlobalTheory.CrysPrism.ShMem.tendsToZero_crystallinePrismShiftedFrobeniusCoeff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T11:29:48.851096+00:00
-- url     : https://prove2.me/submissions/a0ed52e2-5bd0-4c9a-b267-f0545aa2cee7

import Definitions.hex_be.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NatCastNeZeroPs
import Definitions.hex_ce.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TaylorShiftFrobeniusMemDividedTwoVariableGenerat
import Theorems.hex_ff.hex_8f.Thm_GlobalTheory_CrysPrism_ShMem_eventually_dvd
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_a5.hex_e0.Thm_GlobalTheory_Decompl_Near_mono
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Filter GlobalTheory.CrysPrism
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.CrysPrism GlobalTheory.CrysPrism.ShMem
variable {l : ℕ} [hl : Fact l.Prime] {a : ℕ} [NeZero a]
namespace GlobalTheory.CrysPrism.ShMem
theorem _root_.solution {e : ℕ} [NeZero e] (x : (Wq l a)⟦X⟧) : LTo0 l (wSh l a e x) := fun r =>
  (eventually_dvd (l := l) (e := e) r).mono fun p hp => by
    have h := Nat.cast_dvd_cast (α := Wq l a) hp
    rw [Nat.cast_pow] at h
    exact h.mul_right _
end GlobalTheory.CrysPrism.ShMem
