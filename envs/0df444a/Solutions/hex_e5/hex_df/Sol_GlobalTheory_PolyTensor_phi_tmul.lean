-- Prove2me | solution 1 for GlobalTheory.PolyTensor.phi_tmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T18:48:18.866922+00:00
-- url     : https://prove2.me/submissions/63fe0a36-04af-4cb6-a7b6-34d30e01346a

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_eb.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolySubComm
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.LKRes
open scoped TensorProduct
open GlobalTheory GlobalTheory.PolyTensor
variable (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] (PadicAlgCl p)) (n : ℕ)
  (γ : Matrix (Fin n) (Fin n) K)
variable (r : ℕ)
namespace GlobalTheory.PolyTensor
theorem _root_.solution (b : PolyAlg p K n γ) (q : Qr p r) :
    phi p K n γ r (b ⊗ₜ q) = (val p K n γ b).map (inclK p K r) * algebraMap (KQ p K r) _ (inclQ p K r q) := by
  unfold phi
  exact Algebra.TensorProduct.lift_tmul _ _ _ b q
end GlobalTheory.PolyTensor
