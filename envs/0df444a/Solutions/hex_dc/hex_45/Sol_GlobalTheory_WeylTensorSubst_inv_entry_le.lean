-- Prove2me | solution 1 for GlobalTheory.WeylTensorSubst.inv_entry_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T06:36:25.087306+00:00
-- url     : https://prove2.me/submissions/e6449f11-9939-46b4-93c4-b131c726e7aa

import Mathlib
import Definitions.hex_72.hex_70.Def_Formalism_UnipotentAdelicQuotients_WeylLatDual
import Definitions.hex_6e.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolFunApply
import Definitions.hex_49.hex_85.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeylRowActionMemWeylLatticeSquare
import Definitions.hex_4b.hex_e3.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LClosedeqLemmas
import Definitions.hex_47.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ClosedBallValuationSubringToSubring
import Definitions.hex_68.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeylLatticeDualInvariantUnit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open GlobalTheory GlobalTheory.WeylTensorSubst
variable {p : ℕ} [Fact p.Prime] {N : ℕ}
namespace GlobalTheory.WeylTensorSubst
theorem _root_.solution {g : Matrix (Fin N) (Fin N) ℂ_[p]} (hg : ∀ a b, ‖g a b‖ ≤ 1) (hd : ‖g.det‖ = 1) (a b : Fin N) :
    ‖g⁻¹ a b‖ ≤ 1 := by
  let O := ball p
  let Mo : Matrix (Fin N) (Fin N) O := fun a b => ⟨g a b, hg a b⟩
  have hM : g = Mo.map O.subtype := by ext a b; rfl
  have hadj : g.adjugate a b = ((Mo.adjugate a b : O) : ℂ_[p]) := by
    have h := RingHom.map_adjugate O.subtype Mo
    rw [hM]
    exact (congrFun (congrFun h a) b).symm
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv', norm_mul, norm_inv, hd, inv_one, one_mul,
    hadj]
  exact (Mo.adjugate a b).2
end GlobalTheory.WeylTensorSubst
