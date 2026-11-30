-- Prove2me | solution 1 for CrystallineSemistableComparison.HT.CoA.one_tmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:09:45.659569+00:00
-- url     : https://prove2.me/submissions/eface716-6e89-4ad7-8a6e-f9507849052c

import Mathlib
import Definitions.hex_b1.hex_5e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_CapOComp
import Definitions.hex_70.hex_64.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_OneTmul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open TensorProduct
open CrystallineSemistableComparison CrystallineSemistableComparison.HT CrystallineSemistableComparison.HT.CoA
open Pb
variable {K B E : Type} [Field K] [CommRing B] [Algebra K B] [CommRing E] (θ : B →+* E)
namespace CrystallineSemistableComparison.HT.CoA
theorem _root_.solution {N : Type} [AddCommGroup N] [Module K N] {M H : Type 1} [AddCommGroup M] [Module K M] [AddCommGroup H] [Module K H]
    (lam : N →+ E) (hl : ∀ (k : K) n, lam (k • n) = θ (algebraMap K B k) * lam n) (e : H ≃ₗ[K] M) (n : N) (y : H)
    (φ : Module.Dual K H) : one θ lam hl e (n ⊗ₜ e y) φ = lam n * θ (algebraMap K B (φ y)) := by
  unfold one
  rw [TensorProduct.liftAddHom_tmul]
  simp
end CrystallineSemistableComparison.HT.CoA
