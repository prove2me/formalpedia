-- Prove2me | Theorems.hex_34.hex_95.Thm_PositivityTheory_RgUd_TP_Nil_Four_fourier_transform_on_base
-- name    : PositivityTheory.RgUd.TP.Nil.Four.fourier_transform_on_base
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-10T21:07:49.165027+00:00
-- url     : https://prove2.me/theorems/3495cde4-0350-58e4-80f2-19bf6e555e2f
-- title:
--   Four: fourier transform on base
-- statement:
--   The Four construction uses the fourier transform on base property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/TwistedPieces/IntegralParts/HaarFourierSupport/FourierTransformTranslationInvariant.lean#L39-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/TwistedPieces/IntegralParts/HaarFourierSupport/FourierTransformTranslationInvariant.lean#L39-L42

import Definitions.hex_86.hex_ee.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_IntegralParts_HaarFourierSupport_PartialFourierFirstCoordinates
import Definitions.hex_68.hex_7b.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_IntegralParts_HaarFourierSupport_FourierTransformTranslationInvariant
import Theorems.hex_ad.hex_27.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_pi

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

theorem PositivityTheory.RgUd.TP.Nil.Four.fourier_transform_on_base (f : Sp k n → ℂ) {x : Matrix (Fin n) (Fin n) k} (hx : x ∈ Bz Z) (v : Fin n → k) :
    phi0 ψ ν h f (x, v) = ∫ u, f (E Z u, v) * (ψ (u ⬝ᵥ D τ Z x) : ℂ) ∂(Measure.pi fun _ => ν) := by sorry
