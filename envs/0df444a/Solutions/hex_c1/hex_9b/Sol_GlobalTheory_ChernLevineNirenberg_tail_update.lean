-- Prove2me | solution 1 for GlobalTheory.ChernLevineNirenberg.tail_update
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T10:08:27.864871+00:00
-- url     : https://prove2.me/submissions/45e93415-ca18-470a-8304-5348ebccd43f

import Mathlib
import Definitions.hex_8d.hex_a6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IsPotentialPullbackStatement
import Definitions.hex_d3.hex_c6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PotentialContDiffAt
import Definitions.hex_61.hex_6a.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Stokes
import Definitions.hex_2e.hex_fd.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IntegrableOnTargetOfTsupport
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_93.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedIntegralBoundUnitPotentials

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open GlobalTheory
open GlobalTheory.ChernLevineNirenberg
variable {X : Type} [TopologicalSpace X]
namespace GlobalTheory.ChernLevineNirenberg
theorem _root_.solution {n : ℕ} (Φ : Fin (n + 1) → LocPot X) (k : Fin (n + 1)) (P : LocPot X) :
    Fin.tail (Function.update Φ k P ∘ Equiv.swap 0 k) = Fin.tail (Φ ∘ Equiv.swap 0 k) := by
  funext j
  simp only [Fin.tail, Function.comp_apply]
  apply Function.update_of_ne
  intro h
  have := (Equiv.swap 0 k).injective (h.trans (Equiv.swap_apply_left 0 k).symm)
  exact Fin.succ_ne_zero j this
end GlobalTheory.ChernLevineNirenberg
