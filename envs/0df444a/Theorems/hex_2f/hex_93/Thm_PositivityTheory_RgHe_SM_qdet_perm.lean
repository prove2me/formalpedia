-- Prove2me | Theorems.hex_2f.hex_93.Thm_PositivityTheory_RgHe_SM_qdet_perm
-- name    : PositivityTheory.RgHe.SM.qdet_perm
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:59:10.169457+00:00
-- url     : https://prove2.me/theorems/2f9385d7-2763-5429-a325-bc5a01e13983
-- title:
--   SM: qdet perm
-- statement:
--   The SM construction uses the qdet perm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/WordSpans/RrCompCastSucc.lean#L26-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/WordSpans/RrCompCastSucc.lean#L26-L29

import Definitions.hex_7c.hex_3a.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_WordSpans_WordSpan
import Definitions.hex_79.hex_b4.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_QmRowExp
import Definitions.hex_ee.hex_84.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_QmColExp
import Definitions.hex_ed.hex_1d.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_WordSpans_RrCompCastSucc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open PositivityTheory PositivityTheory.RgHe PositivityTheory.RgHe.SM
open Formalism.REAL Formalism.FourierDecayAlt.P.CapelliAbstractCharacter
variable {A : Type} [Ring A] [Algebra ℂ A]

theorem PositivityTheory.RgHe.SM.qdet_perm {n : ℕ} (E : Fin n → Fin n → A) (hE : GlRel E) (τ : Equiv.Perm (Fin n)) (u : ℂ) :
    qminor E τ τ u = qdet E u := by sorry
