-- Prove2me | solution 1 for GlobalTheory.DetShiftWeyl.eval_fullMinor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T07:46:47.816165+00:00
-- url     : https://prove2.me/submissions/40cad1fa-3275-478a-8c1c-6d9fbb074b99

import Mathlib
import Definitions.hex_72.hex_70.Def_Formalism_UnipotentAdelicQuotients_WeylLatDual
import Definitions.hex_6e.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolFunApply
import Definitions.hex_5a.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DetPowerProductMulMemDelWShiftIff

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
theorem _root_.solution {K : Type} [CommRing K] (N : ℕ) (Y : Matrix (Fin N) (Fin N) K) :
    MvPolynomial.eval (fun k : Fin N × Fin N => Y k.1 k.2)
      (MvPolynomial.map (Int.castRingHom K) (lpMinor ℤ (r := N) (n := N) N le_rfl le_rfl)) = Y.det := by
  unfold lpMinor
  rw [RingHom.map_det, RingHom.map_det]
  congr 1
  ext i j
  simp [Fin.castLE_refl]
end GlobalTheory.DetShiftWeyl
