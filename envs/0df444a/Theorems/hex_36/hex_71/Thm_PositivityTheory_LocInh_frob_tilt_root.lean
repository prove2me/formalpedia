-- Prove2me | Theorems.hex_36.hex_71.Thm_PositivityTheory_LocInh_frob_tilt_root
-- name    : PositivityTheory.LocInh.frob_tilt_root
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:50:46.757479+00:00
-- url     : https://prove2.me/theorems/3671b78c-f1a8-5fec-b2fd-459bc3e9713b
-- title:
--   Loc Inh: frob tilt root
-- statement:
--   The Loc Inh construction uses the frob tilt root property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/FrobAinfMapFrobenius.lean#L123-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/FrobAinfMapFrobenius.lean#L123-L140

import Mathlib
import Definitions.hex_e6.hex_43.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_ExistsMapEqOfPowMul
import Definitions.hex_77.hex_ce.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_FrobAinfMapFrobenius
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.LocInh
open GroundTheory.PAdicHodge Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {l : ℕ} [Fact l.Prime]

theorem PositivityTheory.LocInh.frob_tilt_root {c : ℂ_[l]} {m : ℕ} (hm : 0 < m) (hc : m.Coprime l)
    (x : PreTilt ↥(normInteger ℂ_[l]) l) (y : ℕ → ↥(normInteger ℂ_[l]))
    (h1 : ∀ k, (y k : ℂ_[l]) ^ (l ^ k) = c) (h2 : ∀ k, y k ^ m = 1)
    (h3 : ∀ k, PreTilt.coeff k x = Ideal.Quotient.mk _ (y k)) :
    x ^ m = 1 ∧ ((PreTilt.untilt x : ↥(normInteger ℂ_[l])) : ℂ_[l]) = c := by sorry
