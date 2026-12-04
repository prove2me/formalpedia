-- Prove2me | Theorems.hex_25.hex_1a.Thm_Formalism_FourierDecayAlt_P_CutSE_pairAt_hasFDerivAt
-- name    : Formalism.FourierDecayAlt.P.CutSE.pairAt_hasFDerivAt
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T06:54:19.535619+00:00
-- url     : https://prove2.me/theorems/251ae1f6-ba5d-534f-a692-49a800c2f770
-- title:
--   Cut SE: pair At has FDeriv At
-- statement:
--   The Cut SE construction uses the pair At has FDeriv At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSEPairAtDeriv.lean#L261-L352
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSEPairAtDeriv.lean#L261-L352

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
variable {k r : ℕ} {z z' : Fin (2 * r + k + 1) → ℂ} {Wp Wq : Type} [NormedAddCommGroup Wp]
  [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp]
  [FiniteDimensional ℂ Wq] {π : Mx k r → (Wp →L[ℂ] Wp)} {π' : Mx k r → (Wq →L[ℂ] Wq)}

theorem Formalism.FourierDecayAlt.P.CutSE.pairAt_hasFDerivAt (X : ActualOps k r z z' π π') (μ : Measure (Mt k r))
    (hμ : B.IsHaarOn (Glev k r (Fin.last r)) μ) (l : Fin r) (Φ Ψ : RadSp k r z z' π π')
    (hΦ : Φ ∈ lcSub k r z z' π π') (hΨ : Ψ ∈ lcSub k r z z' π π') (y : Fin r → ℂ) {t : ℂ} (ht : t ≠ 0)
    (hyO : Function.update y l t ∈ OmX r) :
    HasFDerivAt (fun s => pairAt μ Φ Ψ (Function.update y l s))
      (wl (pairAt μ (dT X l Φ) Ψ (Function.update y l t) + pairAt μ Φ (dTb X l Ψ) (Function.update y l t))
        (pairAt μ (dTb X l Φ) Ψ (Function.update y l t) + pairAt μ Φ (dT X l Ψ) (Function.update y l t))) t := by sorry
