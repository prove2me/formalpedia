-- Prove2me | solution 1 for GlobalTheory.AinfK.finrank_WO
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T11:33:52.280232+00:00
-- url     : https://prove2.me/submissions/7307c527-dc3e-4f2e-a7f9-ec28c0582a29

import Mathlib
import Definitions.hex_69.hex_66.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowEqOfRoot
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_99.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfInAMul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.BKReal GlobalTheory.Prism IsLocalRing Formalism.BasicNotions.Examples₂.LB
open scoped Formalism.Per TensorProduct
open GlobalTheory GlobalTheory.AinfK
variable {l : ℕ} [hl : Fact l.Prime] (K : FinExt l)
namespace GlobalTheory.AinfK
theorem _root_.solution : Module.finrank (W0 K) ↥(OL K) = Module.finrank ↥(K0 K) ↥K.1 := by
  have := free_Wq l (fK K)
  have h1 := Module.finrank_mul_finrank ℤ_[l] (W0 K) ↥(OL K)
  have h2 := Module.finrank_mul_finrank ℚ_[l] ↥(K0 K) ↥K.1
  have h3 : Module.finrank ℤ_[l] ↥(OL K) = Module.finrank ℚ_[l] ↥K.1 :=
    (IsFractionRing.finrank_eq ℤ_[l] ℚ_[l] ↥(OL K) ↥K.1).symm
  rw [finrank_Wq, h3, ← h2] at h1
  exact Nat.eq_of_mul_eq_mul_left (NeZero.pos (fK K)) h1
end GlobalTheory.AinfK
