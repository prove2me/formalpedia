-- Prove2me | solution 1 for P2M_CrystallineSemistableComparison_gamma_lin__064a0e778c06
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:38:39.129235+00:00
-- url     : https://prove2.me/submissions/bec8ab98-653b-4a94-b7a3-05eb95ca2f97

import Mathlib
import Definitions.hex_06.hex_94.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_ThetaSetupAlgebraMaps
import Definitions.hex_fb.hex_36.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_GammaIndependence_HomApply
import Definitions.hex_dc.hex_82.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_GammaIndependence_GammaKey
import Theorems.hex_c7.hex_30.Thm_CrystallineSemistableComparison_t_pow_ne
import Theorems.hex_d8.hex_06.Thm_P2M_CrystallineSemistableComparison_gamma_key__f2ca0b39e8e2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TensorProduct
open CrystallineSemistableComparison
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)} {R : Per l K} {G : Model l K → Prop}
  {D : Dat R}
variable (hF : R.Facts) (β : BMap G D) (κ : PMap G D)
namespace CrystallineSemistableComparison
theorem _root_.solution {M : Model l K} {a : D.Ch M} (hM : G M) {j : ℕ} (y : (D.A a).N j) (k : K)
    (φ : Module.Dual K (HdR M.q j)) : gamma hF β κ a j y (k • φ) = R.o k * gamma hF β κ a j y φ := by
  have h1 := gamma_key' hF β κ hM y (k • φ)
  rw [κ.lin' a hM, gamma_key' hF β κ hM] at h1
  apply mul_left_cancel₀ (t_pow_ne hF (gN β a hM j))
  linear_combination -h1
end CrystallineSemistableComparison
