-- Prove2me | Theorems.hex_1e.hex_ee.Thm_GlobalTheory_RawThetaSup_norm_evR_le
-- name    : GlobalTheory.RawThetaSup.norm_evR_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T01:10:45.942559+00:00
-- url     : https://prove2.me/theorems/1eeec0e3-54de-5f1b-bb14-676614e6803f
-- title:
--   Raw Theta Sup: norm ev R le
-- statement:
--   The Raw Theta Sup construction uses the norm ev R le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormRawThetaSeriesIndexBoundLeSqrt.lean#L54-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormRawThetaSeriesIndexBoundLeSqrt.lean#L54-L116

import Mathlib
import Definitions.hex_d1.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_NormShortGeneratorEvalLeOrthonormalFrame
import Definitions.hex_fd.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolSub0LeSpanRaw
import Definitions.hex_f0.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormRawThetaSeriesIndexBoundLeSqrt
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_92.hex_f6.Thm_GlobalTheory_Dict_ShortPoint_norm_evR_le
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi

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
set_option maxHeartbeats 1000000

theorem GlobalTheory.RawThetaSup.norm_evR_le (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Geo.Tor.Level H)
    (Xo : Moduli Dw l) (c : Coeff l) (σ : c.F →+* ℂ) (r : ℕ) (U : Formalism.L2.PjFree.Unf Xo c σ r)
    (hσ : Formalism.L2.PjFree.GoodEmb c σ) (hU : Formalism.L2.PjFree.IsUnf U) (hr1 : 1 ≤ r) (t : ℝ) (ht : 0 < t)
    (hct : ∀ k τ, (U.X k).c τ = t) (a : (E →+* ℂ) × ℕ → ℕ) (n : ℕ) (hDom : Dom a n) [StarRing (𝓞 E)]
    (nab : NabV Xo c) (hnab : IsNab Xo c nab) (Λ : GenLat E n) (N : ℕ) (w : (Fin n → LevQ Dw l) → c.F)
    (hw1 : ∀ q, ‖σ (w q)‖ ≤ 1) (P : MvPolynomial (LtN Dw n) c.F) (f : Rul Xo c) (hΛu : Λ.Unimod) (hΛt : Λ.TrivAt l.M)
    (hΛl : Λ.LevOK N l.M) (hP : P ∈ harmL c Λ a) (hf : f ∈ sec Xo c a n)
    (hraw : ∀ (p : TRing c.F) (y : FrPt Xo c p.R), thLaValAt Xo c nab w Λ N P y (f p y))
    (k : U.Comp) (x : (U.X k).dom) (hxo : (U.X k).IsOrtho x.1) (lam : ℝ) (hlam : 0 < lam)
    (hlam2 : lam ^ 2 ≤ (U.X k).firstMinimumSq x.1) :
    ‖Formalism.L2.PjFree.toC (evR Xo c f (U.un k x))‖ ≤
      Real.sqrt (((Λ.Ln.toAddSubgroup.addSubgroupOf Λ.La.toAddSubgroup).index : ℝ) ^ r) *
      ((∑ m ∈ P.support, ‖σ (P.coeff m)‖) * (Real.pi * Real.exp 1 * t * (Formalism.L2.Pj.DF Dw a : ℕ)) ^ (((Formalism.L2.Pj.DF Dw a : ℕ) : ℝ) / 2) * Real.sqrt 2 * (1 + 4 * Real.sqrt (2 * (fdeg E * r : ℕ) * n) * (2 * (fdeg E : ℝ) ^ ((3 : ℝ) / 2) * n ^ 2 * rdE E) / (Real.sqrt Real.pi * lam)) ^ (fdeg E * r * n)) := by sorry
