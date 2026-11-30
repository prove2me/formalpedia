-- Prove2me | Theorems.hex_19.hex_dd.Thm_P2M_CrystallineSemistableComparison_Auxfm___apply_84d6cddc5078
-- name    : P2M_CrystallineSemistableComparison_Auxfm___apply_84d6cddc5078
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:46:54.22799+00:00
-- url     : https://prove2.me/theorems/19ddefb1-6eca-5d25-bfb7-fc8de4cef724
-- title:
--   P2 M Crystalline Semistable Comparison Auxfm   apply 84d6cddc5078: P2 M Crystalline Semistable Comparison Auxfm   apply 84d6cddc5078
-- statement:
--   The P2 M Crystalline Semistable Comparison Auxfm   apply 84d6cddc5078 construction uses the P2 M Crystalline Semistable Comparison Auxfm   apply 84d6cddc5078 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/CechPairings/DoubleComplexMapMemTotal.lean#L112-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/CechPairings/DoubleComplexMapMemTotal.lean#L112-L112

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

theorem P2M_CrystallineSemistableComparison_Auxfm___apply_84d6cddc5078 (φ : DCx.Hom K L (RingHom.id R)) (x : ∀ p q, K.X p q) (p q : ℕ) : Φ φ x p q = φ.f p q (x p q) := by sorry

alias «CrystallineSemistableComparison».«Auxfm».«Φ_apply» := P2M_CrystallineSemistableComparison_Auxfm___apply_84d6cddc5078
