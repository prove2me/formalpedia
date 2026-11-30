-- Prove2me | Theorems.hex_0e.hex_62.Thm_CrystallineSemistableComparison_P_mapH_htpy
-- name    : CrystallineSemistableComparison.P.mapH_htpy
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:13:16.390131+00:00
-- url     : https://prove2.me/theorems/0e6253ef-7d8b-5531-a430-a5dba91e9f74
-- title:
--   P: map H htpy
-- statement:
--   The P construction uses the map H htpy property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/CechPairings/MapHComp.lean#L45-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/CechPairings/MapHComp.lean#L45-L52

import Mathlib
import Definitions.hex_74.hex_b2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_CechAugRow
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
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

theorem CrystallineSemistableComparison.P.mapH_htpy : ∀ {R R' : Type} [CommRing R] [CommRing R'] {σ : R →+* R'} {K : Cx.{w} R} {L : Cx.{w'} R'} (φ ψ : Cx.Hom K L σ) (h : ∀ n, K.X (n + 1) → L.X n), (∀ x, K.d 0 x = 0 → φ.f 0 x = ψ.f 0 x) → (∀ n x, K.d (n + 1) x = 0 → φ.f (n + 1) x - ψ.f (n + 1) x = L.d n (h n x)) → ∀ n x, φ.mapH n x = ψ.mapH n x := by sorry
