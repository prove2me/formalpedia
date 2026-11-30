-- Prove2me | solution 1 for PI.SchurPlaces.LeviLA.hJ_X_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:18:41.908427+00:00
-- url     : https://prove2.me/submissions/0d75adab-7aec-4e72-ac2c-3310d4234f3b

import Mathlib
import Definitions.hex_74.hex_1b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHDef
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_HermitianCombinationZ
import Theorems.hex_7e.hex_b3.Thm_PI_SchurPlaces_LeviLA_hJ_add_right
import Theorems.hex_33.hex_a0.Thm_PI_SchurPlaces_LeviLA_hJ_smul_right
import Theorems.hex_47.hex_2c.Thm_PI_SchurPlaces_LeviLA_hJ_zero_right
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped ComplexConjugate
open PI PI.SchurPlaces PI.SchurPlaces.LeviLA
open Formalism.L2.SG.HidaSetting
variable {n : ℕ} (ε : Fin n → Bool)
variable {r k : ℕ}
variable {ε} {e f : Fin r → Fin n → ℂ} {z : Fin n → ℂ} {w : Fin k → Fin n → ℂ}
namespace PI.SchurPlaces.LeviLA
theorem _root_.solution {x p : Fin n → ℂ} (hx : x ∈ Xs e) (hp : ∀ a, hJ ε p (e a) = 0) : hJ ε p x = 0 := by
  induction hx using Submodule.span_induction with
  | mem v hv => obtain ⟨a, rfl⟩ := hv; exact hp a
  | zero => exact hJ_zero_right ε p
  | add u v _ _ hu hv => rw [hJ_add_right, hu, hv, add_zero]
  | smul c u _ hu => rw [hJ_smul_right, hu, mul_zero]
end PI.SchurPlaces.LeviLA
