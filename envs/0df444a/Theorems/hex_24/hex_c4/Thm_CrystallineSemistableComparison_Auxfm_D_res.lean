-- Prove2me | Theorems.hex_24.hex_c4.Thm_CrystallineSemistableComparison_Auxfm_D_res
-- name    : CrystallineSemistableComparison.Auxfm.D_res
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:47:00.053322+00:00
-- url     : https://prove2.me/theorems/24c4235e-b756-58d1-bd17-e75d9777522a
-- title:
--   Auxfm: D res
-- statement:
--   The Auxfm construction uses the D res property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/CechPairings/DoubleComplexMapMemTotal.lean#L144-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/CechPairings/DoubleComplexMapMemTotal.lean#L144-L147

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

theorem CrystallineSemistableComparison.Auxfm.D_res (φ : DCx.Hom K L (RingHom.id R)) {n : ℕ} (y : ∀ p q, L.X p q) (hDy : L.D y = 0) (m : R)
    (a : ∀ p q, K.X p q) {w : ∀ p q, L.X p q} (hw : w ∈ Bf L n) :
    L.D (m • y - Φ φ a - w) = - Φ φ (K.D a) := by sorry
