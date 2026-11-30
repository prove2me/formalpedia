-- Prove2me | Theorems.hex_2d.hex_9e.Thm_CrystallineSemistableComparison_Auxfm_inj_step
-- name    : CrystallineSemistableComparison.Auxfm.inj_step
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:47:01.029412+00:00
-- url     : https://prove2.me/theorems/2d9e419c-1ec3-53f0-98c3-481fa868ecf2
-- title:
--   Auxfm: inj step
-- statement:
--   The Auxfm construction uses the inj step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/CechPairings/DoubleComplexMapMemTotal.lean#L333-L411
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/CechPairings/DoubleComplexMapMemTotal.lean#L333-L411

import Mathlib
import Definitions.hex_74.hex_b2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_CechAugRow
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_86.hex_54.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_DcColSurj
import Definitions.hex_7f.hex_60.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_DoubleComplexMapMemTotal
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

theorem CrystallineSemistableComparison.Auxfm.inj_step (φ : DCx.Hom K L (RingHom.id R)) (s : R) (k j : ℕ)
    (hS : SurjUpTo s ((φ.col k).mapH j)) (hI : InjUpTo s ((φ.col k).mapH (j + 1)))
    (x : ∀ p q, K.X p q) (hx : x ∈ K.T (k + j + 1)) (hDx : K.D x = 0)
    (g : ∀ p q, K.X p q) (hg : g ∈ Bf K (k + j + 1)) (t : ∀ p q, L.X p q) (ht : t ∈ L.T (k + j))
    (he : Sup K k (s ^ (2 * k) • x - g)) (hΦ : Φ φ (s ^ (2 * k) • x - g) = L.D t) (htk : Sup L k t) :
    ∃ g ∈ Bf K (k + j + 1), ∃ t ∈ L.T (k + j), Sup K (k + 1) (s ^ (2 * (k + 1)) • x - g) ∧
      Φ φ (s ^ (2 * (k + 1)) • x - g) = L.D t ∧ Sup L (k + 1) t := by sorry
