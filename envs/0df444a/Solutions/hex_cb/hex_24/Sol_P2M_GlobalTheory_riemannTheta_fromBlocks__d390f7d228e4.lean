-- Prove2me | solution 1 for P2M_GlobalTheory_riemannTheta_fromBlocks__d390f7d228e4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T07:57:11.448698+00:00
-- url     : https://prove2.me/submissions/9212b4a7-3a8a-4077-a4a9-b2ed52b51327

import Mathlib
import Definitions.hex_e6.hex_e9.Def_ReciprocityTheory_ThetaQuasiPeriods_PeriodLattice
import Definitions.hex_69.hex_88.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsEventuallyNormRiemannThetaTermLe
import Theorems.hex_2e.hex_b0.Thm_GlobalTheory_riemannTheta_fromBlocks

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex Matrix Filter Topology MeasureTheory
open scoped Real
noncomputable section
open GlobalTheory
variable {ι κ : Type*}
variable [Fintype ι] [Fintype κ]
namespace GlobalTheory
theorem _root_.solution {Ω₁ : Matrix ι ι ℂ} {Ω₂ : Matrix κ κ ℂ} (h₁ : IsSiegel Ω₁)
    (h₂ : IsSiegel Ω₂) (a b : ι ⊕ κ → ℝ) (v : ι ⊕ κ → ℂ) :
    riemannTheta a b (fromBlocks Ω₁ 0 0 Ω₂) v =
      riemannTheta (a ∘ Sum.inl) (b ∘ Sum.inl) Ω₁ (v ∘ Sum.inl) *
        riemannTheta (a ∘ Sum.inr) (b ∘ Sum.inr) Ω₂ (v ∘ Sum.inr) := by
  rw [← riemannTheta_fromBlocks h₁ h₂]
  simp only [Sum.elim_comp_inl_inr]
end GlobalTheory
