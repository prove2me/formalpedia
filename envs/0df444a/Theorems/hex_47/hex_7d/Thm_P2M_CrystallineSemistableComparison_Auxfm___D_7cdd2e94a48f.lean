-- Prove2me | Theorems.hex_47.hex_7d.Thm_P2M_CrystallineSemistableComparison_Auxfm___D_7cdd2e94a48f
-- name    : P2M_CrystallineSemistableComparison_Auxfm___D_7cdd2e94a48f
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:47:00.393454+00:00
-- url     : https://prove2.me/theorems/477d5b4a-c529-55d5-a858-969683dceda1
-- title:
--   P2 M Crystalline Semistable Comparison Auxfm   D 7cdd2e94a48f: P2 M Crystalline Semistable Comparison Auxfm   D 7cdd2e94a48f
-- statement:
--   The P2 M Crystalline Semistable Comparison Auxfm   D 7cdd2e94a48f construction uses the P2 M Crystalline Semistable Comparison Auxfm   D 7cdd2e94a48f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/CechPairings/DoubleComplexMapMemTotal.lean#L114-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/CechPairings/DoubleComplexMapMemTotal.lean#L114-L117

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
variable {R : Type} [CommRing R]
variable (K : DCx.{w} R)
variable {K} {L : DCx.{w'} R}

theorem P2M_CrystallineSemistableComparison_Auxfm___D_7cdd2e94a48f (φ : DCx.Hom K L (RingHom.id R)) (x : ∀ p q, K.X p q) : Φ φ (K.D x) = L.D (Φ φ x) := by sorry

alias «CrystallineSemistableComparison».«Auxfm».«Φ_D» := P2M_CrystallineSemistableComparison_Auxfm___D_7cdd2e94a48f
