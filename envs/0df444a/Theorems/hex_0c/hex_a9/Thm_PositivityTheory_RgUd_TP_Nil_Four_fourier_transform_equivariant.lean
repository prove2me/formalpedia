-- Prove2me | Theorems.hex_0c.hex_a9.Thm_PositivityTheory_RgUd_TP_Nil_Four_fourier_transform_equivariant
-- name    : PositivityTheory.RgUd.TP.Nil.Four.fourier_transform_equivariant
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T15:46:06.445328+00:00
-- url     : https://prove2.me/theorems/0ca9db16-92c4-58a2-9eba-7b5d26228b4b
-- title:
--   Four: fourier transform equivariant
-- statement:
--   The Four construction uses the fourier transform equivariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/TwistedPieces/IntegralParts/HaarFourierSupport/FourierTransformTranslationInvariant.lean#L88-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/TwistedPieces/IntegralParts/HaarFourierSupport/FourierTransformTranslationInvariant.lean#L88-L110

import Definitions.hex_86.hex_ee.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_IntegralParts_HaarFourierSupport_PartialFourierFirstCoordinates
import Definitions.hex_68.hex_7b.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_IntegralParts_HaarFourierSupport_FourierTransformTranslationInvariant
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act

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
open Matrix MeasureTheory GroundTheory.Automorphic.Whittaker GlobalTheory.SplitWeil ValuativeRel
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Nil PositivityTheory.RgUd.TP.Nil.Four
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil PositivityTheory.RgUd.TP
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
variable {τ : Matrix (Fin n) (Fin n) k →ₗ[k] k} {Z : Subalgebra k (Matrix (Fin n) (Fin n) k)}
  [MeasurableSpace k] [BorelSpace k] (ψ : AddChar k Circle) (ν : Measure k) [ν.IsAddHaarMeasure]
  (h : Hyp τ Z)
include h

theorem PositivityTheory.RgUd.TP.Nil.Four.fourier_transform_equivariant {g : GL (Fin n) k} (hg : g ∈ Gz Z) (f : Sp k n → ℂ) {p : Sp k n} (hp : p.1 ∈ Bz Z) :
    phi0 ψ ν h (fun q => f (act g q)) p = phi0 ψ ν h f (act g p) := by sorry
