-- Prove2me | Theorems.hex_26.hex_d9.Thm_CrystallineSemistableComparison_Inj_red_abs
-- name    : CrystallineSemistableComparison.Inj.red_abs
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T00:27:22.388197+00:00
-- url     : https://prove2.me/theorems/26d9f117-cc7e-42d6-adc7-a0fbccb8e1b3
-- title:
--   Inj: red abs
-- statement:
--   The Inj construction uses the red abs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/AdmissibleMinors/RedAbs.lean#L21-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/AdmissibleMinors/RedAbs.lean#L21-L36

import Mathlib
import Definitions.hex_b6.hex_97.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdmissibleMinors_RedAbs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CrystallineSemistableComparison CrystallineSemistableComparison.Inj

theorem CrystallineSemistableComparison.Inj.red_abs {k B V : Type*} [Field k] [CommRing B] [AddCommGroup V] [Module k V] (q : k →+* B) (S : AddSubgroup B)
    (hS : ∀ x s, s ∈ S → q x * s ∈ S) {ι : Type*} [Fintype ι] (f : ι → Module.Dual k V)
    (hf : ∀ v, (∀ i, f i v = 0) → v = 0) {n : ℕ} (b : Module.Basis (Fin n) k V) (z : Fin n → B)
    (hy : ∀ i, ∑ m, z m * q (f i (b m)) ∈ S) (m' : Fin n) : z m' ∈ S := by sorry
