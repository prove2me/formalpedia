-- Prove2me | solution 1 for GlobalTheory.DetShiftWeyl.detPoly_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T07:56:41.890997+00:00
-- url     : https://prove2.me/submissions/19a8ddb0-811a-4cdb-a3c6-958dcb894bc5

import Mathlib
import Definitions.hex_72.hex_70.Def_Formalism_UnipotentAdelicQuotients_WeylLatDual
import Definitions.hex_6e.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolFunApply
import Definitions.hex_5a.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DetPowerProductMulMemDelWShiftIff
import Theorems.hex_9b.hex_c1.Thm_GlobalTheory_DetShiftWeyl_polFun_detPoly

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DetShiftWeyl
open MvPolynomial WeylLatticeDuality GlobalTheory.IntegralityCompare
namespace GlobalTheory.DetShiftWeyl
theorem _root_.solution (K : Type) [CommRing K] [Nontrivial K] {T : Type} [Fintype T] (N : ℕ) (k : T → ℕ) :
    detPoly K N k ≠ 0 := by
  intro h
  have := polFun_detPoly K N k (fun _ => 1)
  rw [h] at this
  simp [polFun] at this
end GlobalTheory.DetShiftWeyl
