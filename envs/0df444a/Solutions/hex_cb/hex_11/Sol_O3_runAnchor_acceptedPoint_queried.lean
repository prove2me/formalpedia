-- Prove2me | solution 1 for O3.runAnchor_acceptedPoint_queried
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:53:06.934806+00:00
-- url     : https://prove2.me/submissions/b3ec6046-b2e9-43db-ba8b-2a12f20c9520

import Definitions.hex_7c.hex_73.Def_O3_Stage3Anchor
import Definitions.hex_f1.hex_b7.Def_O3_Stage12AAnchorMachine
import Theorems.hex_d6.hex_12.Thm_O3_Stage2RouteD_dualityMap_zero
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
attribute [local simp] O3.Stage2RouteD.dualityMap_zero
attribute [local simp] O3.lpNorm_neg
attribute [local simp] O3.lpNorm_zero
attribute [local simp] O3.lpPower_neg
attribute [local simp] O3.lpPower_zero
attribute [local simp] O3.pairing_neg_left
attribute [local simp] O3.pairing_neg_right



set_option autoImplicit true
open O3
namespace O3
theorem _root_.solution (oracle : PairOracle d)
    (cfg : AnchorConfig d) :
    ∀ {fuel epoch : ℕ} {history : OracleTrace d} {ar : AnchorResult d},
      runAnchor oracle cfg fuel epoch history = some ar →
      WasQueried ar.observations ar.acceptedPoint := by
  intro fuel
  induction fuel with
  | zero =>
      intro epoch history ar hrun
      simp [runAnchor] at hrun
  | succ fuel ih =>
      intro epoch history ar hrun
      rw [runAnchor] at hrun
      let D := anchorRadius cfg.G cfg.M₀ epoch
      let y := anchorProbePoint cfg.q cfg.x₀ cfg.g₀ cfg.G cfg.M₀ epoch
      by_cases hpass : oracle.value y ≤ cfg.f₀ - cfg.G * D / 2
      · dsimp only [D, y] at hpass
        simp [hpass] at hrun
        subst ar
        refine ⟨oracle.observe y, ?_, rfl⟩
        simp [y]
      · dsimp only [D, y] at hpass
        simp only [hpass, ↓reduceIte] at hrun
        exact ih hrun
end O3
