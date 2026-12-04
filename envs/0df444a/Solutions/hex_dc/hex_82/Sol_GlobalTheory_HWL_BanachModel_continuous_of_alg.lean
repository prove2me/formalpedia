-- Prove2me | solution 1 for GlobalTheory.HWL.BanachModel.continuous_of_alg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:17:32.433461+00:00
-- url     : https://prove2.me/submissions/6a74e318-0c04-41a0-8d95-44dbc76c16f2

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_c6.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowMulMemLatIff
import Definitions.hex_41.hex_40.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodOfComplete
import Definitions.hex_b9.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAddValuationFinExt
import Definitions.hex_7c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemDeRhamFiltrationOfForallAinfLattice
import Definitions.hex_78.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsNormedAway
import Definitions.hex_1e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCoeffTensorAcrisWithFrobeniusGaloisStatement
import Definitions.hex_95.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBanachModelTensorAcris
import Theorems.hex_f4.hex_ac.Thm_P2M_GlobalTheory_HWL_BanachModel_inv_pos__8185c253d8ea
import Theorems.hex_33.hex_30.Thm_P2M_GlobalTheory_HWL_BanachModel_inv_lt_one__60f20cfcf5af
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL
open GlobalTheory GlobalTheory.HWL GlobalTheory.HWL.BanachModel
variable {p : ℕ} {A N : Type} [CommRing A] [NormedCommRing N] [Algebra A N]
namespace GlobalTheory.HWL.BanachModel
theorem _root_.solution (hp : 2 ≤ p)
    (hn : ∀ (x : N) (r : ℕ), ‖x‖ ≤ ((p : ℝ)⁻¹) ^ r ↔ ∃ y : A, x = (p : N) ^ r * algebraMap A N y)
    (f : N →+* N) (f₀ : A →+* A) (hf : ∀ y, f (algebraMap A N y) = algebraMap A N (f₀ y)) :
    Continuous f := by
  refine continuous_of_continuousAt_zero f ?_
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨r, hr⟩ := exists_pow_lt_of_lt_one hε (inv_lt_one' hp)
  refine ⟨_, pow_pos (inv_pos' hp) r, fun x hx => ?_⟩
  rw [dist_zero_right] at hx
  obtain ⟨y, rfl⟩ := (hn x r).mp hx.le
  rw [map_zero, dist_zero_right]
  refine lt_of_le_of_lt ((hn _ r).mpr ⟨f₀ y, ?_⟩) hr
  rw [map_mul, map_pow, map_natCast, hf]
end GlobalTheory.HWL.BanachModel
