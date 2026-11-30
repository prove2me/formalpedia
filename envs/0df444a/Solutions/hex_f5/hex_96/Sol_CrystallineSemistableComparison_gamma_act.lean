-- Prove2me | solution 1 for CrystallineSemistableComparison.gamma_act
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:38:17.706955+00:00
-- url     : https://prove2.me/submissions/380bc9f3-f6dd-4e8b-b744-dc04626f5af6

import Mathlib
import Definitions.hex_06.hex_94.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_ThetaSetupAlgebraMaps
import Definitions.hex_fb.hex_36.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_GammaIndependence_HomApply
import Definitions.hex_dc.hex_82.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_GammaIndependence_GammaKey
import Theorems.hex_c7.hex_30.Thm_CrystallineSemistableComparison_t_pow_ne
import Theorems.hex_66.hex_24.Thm_CrystallineSemistableComparison_gamma_key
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
theorem _root_.solution (hL : D.Laws G) {M : Model l K} {a : D.Ch M} (hM : G M) {j : ℕ} (σ : K.fixingSubgroup)
    (y : (D.A a).N j) (φ : Module.Dual K (HdR M.q j)) :
    gamma hF β κ a j ((D.A a).act j σ y) φ = R.σ σ (gamma hF β κ a j y φ) := by
  have h1 := gamma_key hF β κ hM (x := (D.H a).act j σ (gX β a hM j y)) (c := R.σA σ (R.t ^ gN β a hM j))
    (y := (D.A a).act j σ y) (by rw [β.act a hM, gX_spec, hL.act_smul]) φ
  rw [κ.act a hM, gamma_key' hF β κ hM, map_mul, hF.i_σ] at h1
  have ht : R.σ σ (R.i (R.t ^ gN β a hM j)) ≠ 0 := (map_ne_zero _).2 (t_pow_ne hF _)
  exact (mul_left_cancel₀ ht h1).symm
end CrystallineSemistableComparison
