-- Prove2me | Theorems.hex_01.hex_70.Thm_GlobalTheory_RawThetaSup_thLaValAt_evR
-- name    : GlobalTheory.RawThetaSup.thLaValAt_evR
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T07:08:35.835436+00:00
-- url     : https://prove2.me/theorems/0170a06f-50ae-5dda-955c-224f50c69c9b
-- title:
--   Raw Theta Sup: th La Val At ev R
-- statement:
--   The Raw Theta Sup construction uses the th La Val At ev R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormRawThetaSeriesIndexBoundLeSqrt.lean#L33-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormRawThetaSeriesIndexBoundLeSqrt.lean#L33-L50

import Mathlib
import Definitions.hex_d1.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_NormShortGeneratorEvalLeOrthonormalFrame
import Definitions.hex_fd.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolSub0LeSpanRaw
import Definitions.hex_f0.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormRawThetaSeriesIndexBoundLeSqrt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj Formalism.L2.PjFree
open scoped ComplexConjugate Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Dict
open GlobalTheory GlobalTheory.RawThetaSup
open GlobalTheory.Dict.ShortPoint

theorem GlobalTheory.RawThetaSup.thLaValAt_evR {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H}
    {l : Geo.Tor.Level H} {Xo : Moduli Dw l} {c : Coeff l} [StarRing (𝓞 E)] (nab : NabV Xo c) (hnab : IsNab Xo c nab)
    {n : ℕ} {Λ : GenLat E n} {N : ℕ} (hU : Λ.Unimod) (hT : Λ.TrivAt l.M) (hO : Λ.LevOK N l.M)
    {a : (E →+* ℂ) × ℕ → ℕ} {P : MvPolynomial (LtN Dw n) c.F} (hP : P ∈ harmL c Λ a)
    (w : (Fin n → LevQ Dw l) → c.F) {f : Rul Xo c} (hf : f ∈ sec Xo c a n)
    (h : ∀ (p : TRing c.F) (y : FrPt Xo c p.R), thLaValAt Xo c nab w Λ N P y (f p y))
    (S : Type) [CommRing S] [_root_.IsReduced S] [Algebra c.F S] (y : FrPt Xo c S) :
    thLaValAt Xo c nab w Λ N P y (evR Xo c f y) := by sorry
