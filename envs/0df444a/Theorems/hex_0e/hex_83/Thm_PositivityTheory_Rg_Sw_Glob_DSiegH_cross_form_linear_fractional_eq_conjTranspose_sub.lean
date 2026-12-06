-- Prove2me | Theorems.hex_0e.hex_83.Thm_PositivityTheory_Rg_Sw_Glob_DSiegH_cross_form_linear_fractional_eq_conjTranspose_sub
-- name    : PositivityTheory.Rg.Sw.Glob.DSiegH.cross_form_linear_fractional_eq_conjTranspose_sub
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-05T23:13:13.148187+00:00
-- url     : https://prove2.me/theorems/0e830b4f-e4d9-5d18-91ef-9d19316bf809
-- title:
--   DSieg H: cross form linear fractional eq conj Transpose sub
-- statement:
--   The DSieg H construction uses the cross form linear fractional eq conj Transpose sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/DetNeOfPosDef.lean#L14-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/DetNeOfPosDef.lean#L14-L21

import Definitions.hex_75.hex_8b.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_SmulOneConj
import Definitions.hex_ce.hex_cb.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_DetNeOfPosDef
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ComplexOrder
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob
open PositivityTheory.Rg.Sw.Glob.DSiegH
variable {n : ℕ} {A B C D : Matrix (Fin n) (Fin n) ℂ}

theorem PositivityTheory.Rg.Sw.Glob.DSiegH.cross_form_linear_fractional_eq_conjTranspose_sub (h1 : Aᴴ * C = Cᴴ * A) (h2 : Bᴴ * D = Dᴴ * B) (h3 : Aᴴ * D - Cᴴ * B = 1) (h4 : Bᴴ * C - Dᴴ * A = -1)
    (W : Matrix (Fin n) (Fin n) ℂ) : (A * W + B)ᴴ * (C * W + D) - (C * W + D)ᴴ * (A * W + B) = Wᴴ - W := by sorry
