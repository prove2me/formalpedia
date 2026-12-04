-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.OneSurjC.kill
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T13:40:30.873348+00:00
-- url     : https://prove2.me/submissions/47035b27-93f7-4449-86a1-e96af3a7322c

import Mathlib
import Definitions.hex_5c.hex_75.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_CosieveRes
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_27.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SglMem
import Theorems.hex_bb.hex_8d.Thm_GlobalTheory_CompanionTheory_OneSurjC_Pv_zero
import Theorems.hex_4b.hex_60.Thm_GlobalTheory_CompanionTheory_OneSurjC_Vn_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.OneSurjC
universe w w'
variable {R : Type} [CommRing R]
variable {K : DCx.{w} R}
namespace GlobalTheory.CompanionTheory.OneSurjC
theorem _root_.solution (p a : ℕ) (z : K.X p a) (hz : z ∈ (K.col p).B a) :
    ∃ g, Pv K (p + a) g ∧ Vn K a g ∧ Vn K a (K.D g - K.sgl p a z) := by
  cases a with
  | zero =>
    have h0 : z = 0 := hz
    subst h0
    refine ⟨0, Pv.zero _, Vn.zero _, ?_⟩
    rw [map_zero, map_zero, sub_zero]
    exact Vn.zero _
  | succ a =>
    obtain ⟨u, rfl⟩ := hz
    refine ⟨(-1 : ℤ) ^ p • K.sgl p a u, fun p' q h => ?_, fun p' q h => ?_, fun p' q h => ?_⟩
    · rw [Pi.smul_apply, Pi.smul_apply, K.sgl_ne _ (by omega), smul_zero]
    · rw [Pi.smul_apply, Pi.smul_apply, K.sgl_ne _ (by omega), smul_zero]
    · have e : K.D ((-1 : ℤ) ^ p • K.sgl p a u) = (-1 : ℤ) ^ p • K.sgl (p + 1) a (K.dh p a u) + K.sgl p (a + 1) (K.dv p a u) := by
        rw [map_zsmul, K.D_sgl, smul_add, smul_smul, ← mul_pow]
        simp
      change (K.D ((-1 : ℤ) ^ p • K.sgl p a u) - K.sgl p (a + 1) (K.dv p a u)) p' q = 0
      rw [e, add_sub_cancel_right, Pi.smul_apply, Pi.smul_apply, K.sgl_ne _ (by omega), smul_zero]
end GlobalTheory.CompanionTheory.OneSurjC
