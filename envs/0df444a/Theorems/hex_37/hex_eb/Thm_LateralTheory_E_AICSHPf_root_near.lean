-- Prove2me | Theorems.hex_37.hex_eb.Thm_LateralTheory_E_AICSHPf_root_near
-- name    : LateralTheory.E.AICSHPf.root_near
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T09:40:07.494412+00:00
-- url     : https://prove2.me/theorems/37ebe1e5-1f16-58fd-8b6f-16c020665465
-- title:
--   AICSHPf: root near
-- statement:
--   The AICSHPf construction uses the root near property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/AICSHPf.lean#L8-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/AICSHPf.lean#L8-L36

import Definitions.hex_8a.hex_e6.Def_Development_EtaleCohomology_EtaleSheaves_EtaleBaseChangeFractionFieldIndEtaleOverPolynomi
import Definitions.hex_6f.hex_f9.Def_Development_EtaleCohomology_EtaleSheaves_AICSHPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.AICSHPf

theorem LateralTheory.E.AICSHPf.root_near {T : Type} [CommRing T] [IsDomain T] (hA : ∀ p : Polynomial T, p.Monic → 0 < p.natDegree → ∃ a, p.eval a = 0)
    (P : Ideal T) [P.IsPrime] (a₀ : T) :
    ∀ (n : ℕ) (f : T[X]), f.natDegree = n → f.Monic → f.eval a₀ ∈ P → ∃ a, f.IsRoot a ∧ a - a₀ ∈ P := by sorry
