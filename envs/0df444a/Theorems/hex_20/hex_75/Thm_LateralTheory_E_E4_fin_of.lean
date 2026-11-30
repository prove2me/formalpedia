-- Prove2me | Theorems.hex_20.hex_75.Thm_LateralTheory_E_E4_fin_of
-- name    : LateralTheory.E.E4.fin_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:20:09.199272+00:00
-- url     : https://prove2.me/theorems/2075f398-ec8b-544a-876c-ee7b5fcd52c3
-- title:
--   E4: fin of
-- statement:
--   The E4 construction uses the fin of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/H0TwistOverClosedField.lean#L97-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/H0TwistOverClosedField.lean#L97-L108

import Definitions.hex_bd.hex_c8.Def_Development_EtaleCohomology_EtaleSheaves_EtaleChapterEFour
import Definitions.hex_95.hex_03.Def_Development_EtaleCohomology_EtaleSheaves_H0TwistOverClosedField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.E4

theorem LateralTheory.E.E4.fin_of {A C D E : Type*} [AddCommGroup A] [AddCommGroup C] [AddCommGroup D] [AddCommGroup E] (φ : A →+ C)
    (r : A →+ D) (ψ : E →+ C) [Finite D] [Finite E] (hk : Finite φ.ker) (h : ∀ a, r a = 0 → ∃ b, ψ b = φ a) : Finite A := by sorry
