-- Prove2me | solution 1 for CrystallineSemistableComparison.Auxfm.surj_stage
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T20:06:23.118059+00:00
-- url     : https://prove2.me/submissions/007189d0-e5b6-4f40-aea7-69e256a24681

import Mathlib
import Definitions.hex_74.hex_b2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_CechAugRow
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_86.hex_54.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_DcColSurj
import Definitions.hex_7f.hex_60.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_DoubleComplexMapMemTotal
import Theorems.hex_a4.hex_e6.Thm_CrystallineSemistableComparison_Auxfm_surj_step

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Opposite CrystallineSemistableComparison CrystallineSemistableComparison.CH
universe w w' w'' t t' v u v' u' v'' u''
open CrystallineSemistableComparison CrystallineSemistableComparison.Auxfm
variable {R : Type} [CommRing R] {K : DCx.{w} R} {L : DCx.{w'} R}
namespace CrystallineSemistableComparison.Auxfm
theorem _root_.solution (φ : DCx.Hom K L (RingHom.id R)) (s : R) (n : ℕ)
    (hS : ∀ p q, p + q = n → SurjUpTo s ((φ.col p).mapH q))
    (hI : ∀ p q, p + q = n + 1 → InjUpTo s ((φ.col p).mapH q))
    (y : ∀ p q, L.X p q) (hy : y ∈ L.T n) (hDy : L.D y = 0) :
    ∀ k, k ≤ n + 1 → ∃ a ∈ K.T n, ∃ w ∈ Bf L n, Sup L k (s ^ (2 * k) • y - Φ φ a - w) ∧ Sup K k (K.D a) := by
  intro k
  induction k with
  | zero => intro _; exact ⟨0, Submodule.zero_mem _, 0, Submodule.zero_mem _,
      fun p q h => absurd h (Nat.not_lt_zero _), fun p q h => absurd h (Nat.not_lt_zero _)⟩
  | succ k ih =>
    intro hk
    obtain ⟨a, ha, w, hw, hr, hb⟩ := ih (by omega)
    obtain ⟨q, rfl⟩ : ∃ q, n = k + q := ⟨n - k, by omega⟩
    exact surj_step φ s k q (hS k q rfl) (hI k (q + 1) (by omega)) y hy hDy a ha w hw hr hb
end CrystallineSemistableComparison.Auxfm
