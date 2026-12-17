-- Prove2me | Theorems.hex_20.hex_94.Thm_PositivityTheory_RgUd_TP_Nil_Four_fourier_transform_homothety
-- name    : PositivityTheory.RgUd.TP.Nil.Four.fourier_transform_homothety
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:01:25.749836+00:00
-- url     : https://prove2.me/theorems/2094b1c1-89a2-510f-986f-d92cbbb5336e
-- title:
--   Four: fourier transform homothety
-- statement:
--   The Four construction uses the fourier transform homothety property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/TwistedPieces/IntegralParts/HaarFourierSupport/FourierTransformTranslationInvariant.lean#L169-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/TwistedPieces/IntegralParts/HaarFourierSupport/FourierTransformTranslationInvariant.lean#L169-L191

import Definitions.hex_86.hex_ee.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_IntegralParts_HaarFourierSupport_PartialFourierFirstCoordinates
import Definitions.hex_68.hex_7b.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_IntegralParts_HaarFourierSupport_FourierTransformTranslationInvariant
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

theorem PositivityTheory.RgUd.TP.Nil.Four.fourier_transform_homothety (t : kˣ) (f : Sp k n → ℂ) {p : Sp k n} (hp : p.1 ∈ Bz Z) :
    phi0 ψ ν h f (PositivityTheory.RgUd.TP.Nil.hom t p) =
      ((((nabs k t)⁻¹ ^ dd Z : ℝ)) : ℂ) * phi0 ψ ν h (fun q => f (PositivityTheory.RgUd.TP.Nil.hom t⁻¹ q)) p := by sorry
