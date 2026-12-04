-- Prove2me | Theorems.hex_1d.hex_48.Thm_Formalism_FourierDecayAlt_P_CutSE_slice_bound
-- name    : Formalism.FourierDecayAlt.P.CutSE.slice_bound
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T06:43:00.988641+00:00
-- url     : https://prove2.me/theorems/1d484c03-c7c2-5350-b28f-3dc46f29e00a
-- title:
--   Cut SE: slice bound
-- statement:
--   The Cut SE construction uses the slice bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSEPairAtDeriv.lean#L216-L259
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSEPairAtDeriv.lean#L216-L259

import Definitions.hex_df.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSELeib
import Definitions.hex_ec.hex_46.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSEPairAtDeriv
import Theorems.hex_8c.hex_13.Thm_Formalism_FourierDecayAlt_P_Ux10_slice_bound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerA Formalism.FourierDecayAlt.P5.HerB Formalism.FourierDecayAlt.P5.HerC
  Formalism.FourierDecayAlt.P5.HerD
variable {k r : ℕ} {z z' : Fin (2 * r + k + 1) → ℂ} {Wp Wq : Type} [NormedAddCommGroup Wp]
  [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp]
  [FiniteDimensional ℂ Wq] {π : Mx k r → (Wp →L[ℂ] Wp)} {π' : Mx k r → (Wq →L[ℂ] Wq)}

theorem Formalism.FourierDecayAlt.P.CutSE.slice_bound (Ξ1 Ξ2 : RadSp k r z z' π π') (h1 : Ξ1 ∈ lcSub k r z z' π π') (l : Fin r) (y : Fin r → ℂ)
    {t : ℂ} (ht : Function.update y l t ∈ OmX r) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : Set (Mt k r), IsCompact C ∧ ∃ M : ℝ, ∀ s ∈ Metric.ball t δ, ∀ g : Mt k r,
      ‖B.hsInner ((Ξ1 : Fn k r (Wq →L[ℂ] Wp)) (Function.update y l s) (Matrix.of g))
        ((Ξ2 : Fn k r (Wq →L[ℂ] Wp)) (Function.update y l s) (Matrix.of g))‖ ≤ C.indicator (fun _ => M) g := by sorry
