-- Prove2me | Theorems.hex_17.hex_e1.Thm_LateralTheory_E_HensIntPf_hens
-- name    : LateralTheory.E.HensIntPf.hens
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T09:40:08.681149+00:00
-- url     : https://prove2.me/theorems/17e18159-fcf4-5818-a6f1-38844b36889d
-- title:
--   Hens Int Pf: hens
-- statement:
--   The Hens Int Pf construction uses the hens property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/HensIntPf.lean#L51-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/HensIntPf.lean#L51-L79

import Definitions.hex_8a.hex_e6.Def_Development_EtaleCohomology_EtaleSheaves_EtaleBaseChangeFractionFieldIndEtaleOverPolynomi
import Definitions.hex_bd.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteMaximalSpectrumOfFiniteOfIsLocalRing
import Definitions.hex_0b.hex_e0.Def_Development_EtaleCohomology_EtaleSheaves_HensIntPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsLocalRing Polynomial
open LateralTheory LateralTheory.E LateralTheory.E.HensIntPf

theorem LateralTheory.E.HensIntPf.hens (A B : Type) [CommRing A] [CommRing B] [HenselianLocalRing A] [Nontrivial B] [Algebra A B]
    [Algebra.IsIntegral A B] (hid : ∀ e : B, IsIdempotentElem e → e = 0 ∨ e = 1) : HenselianLocalRing B := by sorry
