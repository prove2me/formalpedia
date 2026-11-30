-- Prove2me | solution 1 for CrystallineSemistableComparison.gamma_fil
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:38:26.443283+00:00
-- url     : https://prove2.me/submissions/967e39b6-c9cf-4717-a9e6-38ae37f0ecbc

import Mathlib
import Definitions.hex_06.hex_94.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_ThetaSetupAlgebraMaps
import Definitions.hex_fb.hex_36.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_GammaIndependence_HomApply
import Definitions.hex_dc.hex_82.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_GammaIndependence_GammaKey
import Theorems.hex_0c.hex_ed.Thm_CrystallineSemistableComparison_gX_fil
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
theorem _root_.solution {M : Model l K} {a : D.Ch M} (hM : G M) (j r : ℕ) (y : (D.A a).N j) (φ : Module.Dual K (HdR M.q j))
    (hφ : ∀ h ∈ FilR M.q j (r + 1), φ h = 0) : R.tB ^ r * gamma hF β κ a j y φ ∈ R.P := by
  obtain ⟨z, hz, e⟩ := κ.fil a hM j (gN β a hM j) r (gX β a hM j y) φ (gX_fil β a hM j y) hφ
  rw [gamma_key' hF β κ hM, map_pow] at e
  have ht : R.tB ^ gN β a hM j ≠ 0 := pow_ne_zero _ hF.t_ne
  have : R.tB ^ r * gamma hF β κ a j y φ = z := by
    apply mul_left_cancel₀ ht
    have e' : R.tB ^ r * (R.tB ^ gN β a hM j * gamma hF β κ a j y φ) = R.tB ^ gN β a hM j * z := e
    linear_combination e'
  rw [this]; exact hz
end CrystallineSemistableComparison
