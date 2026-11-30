-- Prove2me | Theorems.hex_00.hex_ef.Thm_CrystallineSemistableComparison_Auxfm_D_at
-- name    : CrystallineSemistableComparison.Auxfm.D_at
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:46:57.150159+00:00
-- url     : https://prove2.me/theorems/00ef5461-43f5-5eb6-8f7f-8ce16774f45f
-- title:
--   Auxfm: D at
-- statement:
--   The Auxfm construction uses the D at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/CechPairings/DoubleComplexMapMemTotal.lean#L93-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/CechPairings/DoubleComplexMapMemTotal.lean#L93-L100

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

theorem CrystallineSemistableComparison.Auxfm.D_at {k : ℕ} {x : ∀ p q, K.X p q} (hx : Sup K k x) (q : ℕ) :
    K.D x k (q + 1) = (-1 : ℤ) ^ k • K.dv k q (x k q) := by sorry
