-- Prove2me | solution 1 for GlobalTheory.AinfK.thetaK_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T11:35:16.788573+00:00
-- url     : https://prove2.me/submissions/fef56691-a757-405e-ab37-e8d7b43a0317

import Mathlib
import Definitions.hex_69.hex_66.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowEqOfRoot
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_99.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfInAMul
import Theorems.hex_ef.hex_a3.Thm_GlobalTheory_AinfK_thetaK_inA
import Theorems.hex_67.hex_47.Thm_GlobalTheory_MemLoc_FundOnto_untilt_surjective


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
variable {K}
variable (K)
namespace GlobalTheory.AinfK
theorem _root_.solution : Function.Surjective (thetaK K) := fun c => by
  obtain ⟨x, hx⟩ := GlobalTheory.MemLoc.FundOnto.untilt_surjective l c
  exact ⟨inA K (WittVector.teichmuller l x), by rw [thetaK_inA, WittVector.fontaineTheta_teichmuller, hx]⟩
end GlobalTheory.AinfK
