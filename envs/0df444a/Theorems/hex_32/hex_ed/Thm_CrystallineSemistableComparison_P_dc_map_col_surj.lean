-- Prove2me | Theorems.hex_32.hex_ed.Thm_CrystallineSemistableComparison_P_dc_map_col_surj
-- name    : CrystallineSemistableComparison.P.dc_map_col_surj
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:47:21.306167+00:00
-- url     : https://prove2.me/theorems/32ed1a4d-1629-52b0-8028-c4fb03d63a3e
-- title:
--   P: dc map col surj
-- statement:
--   The P construction uses the dc map col surj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/CechPairings/DoubleComplexMapMemTotal.lean#L298-L306
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/CechPairings/DoubleComplexMapMemTotal.lean#L298-L306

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

theorem CrystallineSemistableComparison.P.dc_map_col_surj : ∀ {R : Type} [CommRing R] {K : DCx.{w} R} {L : DCx.{w'} R} (φ : DCx.Hom K L (RingHom.id R)) (s : R) (n : ℕ), (∀ p q, p + q = n → SurjUpTo s ((φ.col p).mapH q)) → (∀ p q, p + q = n + 1 → InjUpTo s ((φ.col p).mapH q)) → SurjUpTo (s ^ (2 * n + 3)) (φ.tot.mapH n) := by sorry
