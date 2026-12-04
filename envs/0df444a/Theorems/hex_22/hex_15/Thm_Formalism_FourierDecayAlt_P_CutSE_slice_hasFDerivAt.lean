-- Prove2me | Theorems.hex_22.hex_15.Thm_Formalism_FourierDecayAlt_P_CutSE_slice_hasFDerivAt
-- name    : Formalism.FourierDecayAlt.P.CutSE.slice_hasFDerivAt
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T06:28:06.386679+00:00
-- url     : https://prove2.me/theorems/22159c30-f1d7-553c-9c46-5bf2a0646a0f
-- title:
--   Cut SE: slice has FDeriv At
-- statement:
--   The Cut SE construction uses the slice has FDeriv At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSEPairAtDeriv.lean#L102-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSEPairAtDeriv.lean#L102-L149

import Definitions.hex_df.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSELeib
import Definitions.hex_ec.hex_46.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSEPairAtDeriv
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
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {z z' : Fin (2 * r + k + 1) → ℂ} {Wp Wq : Type} [NormedAddCommGroup Wp]
  [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp]
  [FiniteDimensional ℂ Wq] {π : Mx k r → (Wp →L[ℂ] Wp)} {π' : Mx k r → (Wq →L[ℂ] Wq)}

theorem Formalism.FourierDecayAlt.P.CutSE.slice_hasFDerivAt (X : ActualOps k r z z' π π') (l : Fin r) (Φ : RadSp k r z z' π π') (y : Fin r → ℂ)
    (g : Mx k r) {s : ℂ} (hs : s ≠ 0) :
    HasFDerivAt (fun s' => (Φ : Fn k r (Wq →L[ℂ] Wp)) (Function.update y l s') g)
      (dSl ((dT X l Φ : Fn k r (Wq →L[ℂ] Wp)) (Function.update y l s) g)
        ((dTb X l Φ : Fn k r (Wq →L[ℂ] Wp)) (Function.update y l s) g)) s := by sorry
