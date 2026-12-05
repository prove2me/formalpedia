-- Prove2me | Theorems.hex_3f.hex_47.Thm_Formalism_FourierDecayAlt_P_CutSE_slDom_of_loc
-- name    : Formalism.FourierDecayAlt.P.CutSE.slDom_of_loc
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T07:09:14.857054+00:00
-- url     : https://prove2.me/theorems/3f474972-ea83-513d-ac76-95fa3242bd14
-- title:
--   Cut SE: sl Dom of loc
-- statement:
--   The Cut SE construction uses the sl Dom of loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSEJSliceAsm.lean#L207-L387
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSEJSliceAsm.lean#L207-L387

import Definitions.hex_df.hex_2a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSEJSliceCut
import Definitions.hex_ec.hex_46.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSEPairAtDeriv
import Definitions.hex_66.hex_e8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSEJSliceAsm
import Theorems.hex_63.hex_71.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_Lead_succ
import Theorems.hex_6b.hex_ce.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_succ
import Theorems.hex_00.hex_02.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_succ
import Theorems.hex_46.hex_3e.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_succ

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

theorem Formalism.FourierDecayAlt.P.CutSE.slDom_of_loc (hS : JSSob2) (hM : JSMeas) (X : ActualOps k r z z' π π') (μ : Measure (Mt k r))
    (hμ : B.IsHaarOn (Glev k r (Fin.last r)) μ) (l : Fin r) (c : Fin r → ℂ) (Φ : RadSp k r z z' π π')
    (hΦ : Φ ∈ lcSub k r z z' π π') (t0 : ℂ) (ht0 : t0 ≠ 0)
    (hloc : ∀ i : Fin 7, ∃ ε : ℝ, 0 < ε ∧ ∃ M : ℝ, ∀ t ∈ Metric.ball t0 ε,
      LevelSquareIntegrable μ l.succ (wd7 X l Φ i) (Function.update c l t) ∧ ‖fs μ l (wd7 X l Φ i) (wd7 X l Φ i) c t‖ ≤ M) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ F : Cf r l.succ → ℝ, Integrable F ∧
      ∀ t ∈ Metric.ball t0 ε, ∀ c' : Cf r l.succ,
        ‖wtI l.succ c' * pairAt μ Φ Φ (glue l.succ (Function.update c l t) c')‖ ≤ F c' := by sorry
