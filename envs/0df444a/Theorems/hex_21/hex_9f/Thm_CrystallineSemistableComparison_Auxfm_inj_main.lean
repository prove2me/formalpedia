-- Prove2me | Theorems.hex_21.hex_9f.Thm_CrystallineSemistableComparison_Auxfm_inj_main
-- name    : CrystallineSemistableComparison.Auxfm.inj_main
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:46:52.467125+00:00
-- url     : https://prove2.me/theorems/219f055d-a86f-54c9-8987-15fe45af8ed9
-- title:
--   Auxfm: inj main
-- statement:
--   The Auxfm construction uses the inj main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/CechPairings/DoubleComplexMapMemTotal.lean#L437-L464
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/CechPairings/DoubleComplexMapMemTotal.lean#L437-L464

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

theorem CrystallineSemistableComparison.Auxfm.inj_main (φ : DCx.Hom K L (RingHom.id R)) (s : R) (n : ℕ)
    (hS : ∀ p q, p + q + 1 = n → SurjUpTo s ((φ.col p).mapH q))
    (hI : ∀ p q, p + q = n → InjUpTo s ((φ.col p).mapH q))
    (x : ∀ p q, K.X p q) (hx : x ∈ K.T n) (hDx : K.D x = 0) (hb : Φ φ x ∈ Bf L n) :
    s ^ (2 * n + 3) • x ∈ Bf K n := by sorry
