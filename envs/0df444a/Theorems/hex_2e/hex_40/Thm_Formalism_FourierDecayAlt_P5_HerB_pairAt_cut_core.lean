-- Prove2me | Theorems.hex_2e.hex_40.Thm_Formalism_FourierDecayAlt_P5_HerB_pairAt_cut_core
-- name    : Formalism.FourierDecayAlt.P5.HerB.pairAt_cut_core
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T17:03:35.422563+00:00
-- url     : https://prove2.me/theorems/2e406df8-28ee-588d-a7f7-d8ac4cc88c4b
-- title:
--   Her B: pair At cut core
-- statement:
--   The Her B construction uses the pair At cut core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PairAtTAdjCut.lean#L21-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PairAtTAdjCut.lean#L21-L64

import Definitions.hex_20.hex_fd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsFderivChiBound
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
import Definitions.hex_f7.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PairAtTAdjCut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate InnerProductSpace ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerB
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerA
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {z z' : Fin (2 * r + k + 1) → ℂ} {Wp Wq : Type} [NormedAddCommGroup Wp]
  [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp]
  [FiniteDimensional ℂ Wq] {π : Mx k r → (Wp →L[ℂ] Wp)} {π' : Mx k r → (Wq →L[ℂ] Wq)}

theorem Formalism.FourierDecayAlt.P5.HerB.pairAt_cut_core (μ : Measure (Mt k r)) (Φ Ψ : RadSp k r z z' π π') (c : Fin r → ℂ)
    (A A' Bo B' : Module.End ℂ (RadSp k r z z' π π')) (W : ℕ → Module.End ℂ (RadSp k r z z' π π'))
    (hW : ∀ n, NF.IsMulZ (W n) (chin n)) (d d' : ℕ → ℂ → ℂ) (M : ℝ)
    (hdc : ∀ n, Continuous (d n)) (hd'c : ∀ n, Continuous (d' n))
    (hd : ∀ n w, ‖d n w‖ ≤ M) (hd' : ∀ n w, ‖d' n w‖ ≤ M)
    (hdl : ∀ w, ∀ᶠ n in atTop, d n w = 0 ∧ d' n w = 0)
    (hA : ∀ n g, (A (W n Φ) : Fn k r (Wq →L[ℂ] Wp)) c g =
      chin n (zetaL k r z z' (Fin.last r) g) • (A Φ : Fn k r (Wq →L[ℂ] Wp)) c g +
        d n (zetaL k r z z' (Fin.last r) g) • (Bo Φ : Fn k r (Wq →L[ℂ] Wp)) c g)
    (hA' : ∀ n g, (A' (W n Ψ) : Fn k r (Wq →L[ℂ] Wp)) c g =
      chin n (zetaL k r z z' (Fin.last r) g) • (A' Ψ : Fn k r (Wq →L[ℂ] Wp)) c g +
        d' n (zetaL k r z z' (Fin.last r) g) • (B' Ψ : Fn k r (Wq →L[ℂ] Wp)) c g)
    (h1 : Integrable (fun x : Mt k r => B.hsInner ((A Φ : Fn k r (Wq →L[ℂ] Wp)) c (Matrix.of x))
      ((Ψ : Fn k r (Wq →L[ℂ] Wp)) c (Matrix.of x))) μ)
    (h2 : Integrable (fun x : Mt k r => B.hsInner ((Φ : Fn k r (Wq →L[ℂ] Wp)) c (Matrix.of x))
      ((A' Ψ : Fn k r (Wq →L[ℂ] Wp)) c (Matrix.of x))) μ)
    (h3 : Integrable (fun x : Mt k r => B.hsInner ((Bo Φ : Fn k r (Wq →L[ℂ] Wp)) c (Matrix.of x))
      ((Ψ : Fn k r (Wq →L[ℂ] Wp)) c (Matrix.of x))) μ)
    (h4 : Integrable (fun x : Mt k r => B.hsInner ((Φ : Fn k r (Wq →L[ℂ] Wp)) c (Matrix.of x))
      ((B' Ψ : Fn k r (Wq →L[ℂ] Wp)) c (Matrix.of x))) μ)
    (hcpt : ∀ n, pairAt μ (A (W n Φ)) (W n Ψ) c = pairAt μ (W n Φ) (A' (W n Ψ)) c) :
    pairAt μ (A Φ) Ψ c = pairAt μ Φ (A' Ψ) c := by sorry
