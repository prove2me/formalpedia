-- Prove2me | Theorems.hex_40.hex_37.Thm_UpperTheory_V_PropA_exists_centres_level
-- name    : UpperTheory.V.PropA.exists_centres_level
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T06:18:44.735799+00:00
-- url     : https://prove2.me/theorems/40378de3-96d8-5432-8d7e-fe7c547f7884
-- title:
--   Prop A: exists centres level
-- statement:
--   The Prop A construction uses the exists centres level property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AdditiveValuationNorms/ExistsCentresLevel.lean#L23-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AdditiveValuationNorms/ExistsCentresLevel.lean#L23-L32

import Mathlib
import Definitions.hex_03.hex_d2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AdditiveValuationNorms_CokLenLeOfRangeLe
import Definitions.hex_b1.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AdditiveValuationNorms_ImportsAlt
import Definitions.hex_3b.hex_f4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AdditiveValuationNorms_DetBound
import Definitions.hex_49.hex_34.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AdditiveValuationNorms_Growth
import Definitions.hex_30.hex_ce.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AdditiveValuationNorms_ImportsFurther
import Definitions.hex_01.hex_82.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AdditiveValuationNorms_ImportsBis
import Definitions.hex_d6.hex_53.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AdditiveValuationNorms_LteNorm
import Definitions.hex_80.hex_d0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AdditiveValuationNorms_NormVal
import Definitions.hex_69.hex_93.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AdditiveValuationNorms_ExistsCentresLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.V UpperTheory.V.PropA
open UpperTheory UpperTheory.V UpperTheory.V.PropA
variable {l : ℕ} [Fact l.Prime] {X : Type} [AddCommGroup X] [Module ℤ_[l] X]

theorem UpperTheory.V.PropA.exists_centres_level {R c : ℕ} (γ : Module.End ℤ_[l] X) {u : ℤ_[l]} (hX : GenBy l R X) (hu : IsLevel l u c) (j : ℕ) :
    ∃ s : Fin R → ℤ_[l], ∀ e : ℕ, twLen γ u e j ≤ ∑ i, (((j + c : ℕ) : ℕ∞) + vl l (s i - e)) := by sorry
