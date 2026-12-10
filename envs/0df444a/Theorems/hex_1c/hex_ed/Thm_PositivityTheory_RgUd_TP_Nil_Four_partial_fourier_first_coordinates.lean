-- Prove2me | Theorems.hex_1c.hex_ed.Thm_PositivityTheory_RgUd_TP_Nil_Four_partial_fourier_first_coordinates
-- name    : PositivityTheory.RgUd.TP.Nil.Four.partial_fourier_first_coordinates
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T12:59:53.321891+00:00
-- url     : https://prove2.me/theorems/1ced9c64-a220-5130-ac42-e8cc50eeaf03
-- title:
--   Four: partial fourier first coordinates
-- statement:
--   The Four construction uses the partial fourier first coordinates property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/TwistedPieces/IntegralParts/HaarFourierSupport/PartialFourierFirstCoordinates.lean#L93-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/TwistedPieces/IntegralParts/HaarFourierSupport/PartialFourierFirstCoordinates.lean#L93-L95

import Definitions.hex_ab.hex_19.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_IntegralParts_HaarFourierSupport_DistribHaarCharAdU
import Definitions.hex_86.hex_ee.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_IntegralParts_HaarFourierSupport_PartialFourierFirstCoordinates
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open Matrix MeasureTheory GroundTheory.Automorphic.Whittaker GlobalTheory.SplitWeil
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Nil PositivityTheory.RgUd.TP.Nil.Four
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil PositivityTheory.RgUd.TP
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
  (τ : Matrix (Fin n) (Fin n) k →ₗ[k] k) (Z : Subalgebra k (Matrix (Fin n) (Fin n) k))
variable {τ Z}
variable (h : Hyp τ Z)

theorem PositivityTheory.RgUd.TP.Nil.Four.partial_fourier_first_coordinates (q : TT τ Z × (Fin (dd Z) → k)) : Hb h (F1 h q) = (q.1, G τ Z *ᵥ q.2) := by sorry
