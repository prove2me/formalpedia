-- Prove2me | Theorems.hex_2f.hex_63.Thm_Formalism_FourierDecayAlt_P_CutSE_OneLetterPf_core
-- name    : Formalism.FourierDecayAlt.P.CutSE.OneLetterPf.core
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T06:19:39.752485+00:00
-- url     : https://prove2.me/theorems/2f6320da-8335-524a-9069-473e60025149
-- title:
--   One Letter Pf: core
-- statement:
--   The One Letter Pf construction uses the core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSEOneLetterDens.lean#L544-L636
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSEOneLetterDens.lean#L544-L636

import Definitions.hex_09.hex_48.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSE2
import Definitions.hex_67.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositionInsertionDiagonalCompat
import Definitions.hex_23.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSEOneLetterDens
import Theorems.hex_3d.hex_8b.Thm_Formalism_FourierDecayAlt_P_B1_core
import Theorems.hex_f6.hex_f7.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_core
import Theorems.hex_a9.hex_99.Thm_Formalism_FourierDecayAlt_P_Dx1_Rel_core
import Theorems.hex_77.hex_c8.Thm_Formalism_FourierDecayAlt_P_Dx2_SL_core
import Theorems.hex_b8.hex_1d.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_core
import Theorems.hex_69.hex_eb.Thm_Formalism_FourierDecayAlt_P_Fr5_core
import Theorems.hex_93.hex_71.Thm_Formalism_FourierDecayAlt_P_G9_core
import Theorems.hex_34.hex_9c.Thm_Formalism_FourierDecayAlt_P_HenselRootsBounded_core
import Theorems.hex_3c.hex_85.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_B_core
import Theorems.hex_b0.hex_33.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_core
import Theorems.hex_75.hex_56.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_Adic_core
import Theorems.hex_63.hex_71.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_Lead_succ
import Theorems.hex_1b.hex_73.Thm_Formalism_FourierDecayAlt_P_MAx1_form
import Theorems.hex_9f.hex_d7.Thm_Formalism_FourierDecayAlt_P_Mx2_form
import Theorems.hex_6b.hex_ce.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_succ
import Theorems.hex_fe.hex_f3.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_pt
import Theorems.hex_1b.hex_00.Thm_Formalism_FourierDecayAlt_P_NthRootMeasurability_core
import Theorems.hex_00.hex_02.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_succ
import Theorems.hex_46.hex_3e.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_succ
import Theorems.hex_ef.hex_91.Thm_Formalism_FourierDecayAlt_P_ScalarCastIdentities_core
import Theorems.hex_1c.hex_c0.Thm_Formalism_FourierDecayAlt_P_StrictBoxOrder_core
import Theorems.hex_67.hex_27.Thm_Formalism_FourierDecayAlt_Q_LeftMultiplicationRule_core

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped Matrix ComplexConjugate
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerA Formalism.FourierDecayAlt.P5.HerB Formalism.FourierDecayAlt.P5.HerC
  Formalism.FourierDecayAlt.P5.HerD
open Formalism.FourierDecayAlt.P.CutSE.OneLetterPf
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] {S : Type} [Fintype S] [DecidableEq S]
  {k r : ℕ} {z z' : Fin (2 * r + k + 1) → ℂ} {π : Mx k r → (Wp →L[ℂ] Wp)} {π' : Mx k r → (Wq →L[ℂ] Wq)}

theorem Formalism.FourierDecayAlt.P.CutSE.OneLetterPf.core (X : ActualOps k r z z' π π') (L : R.LevelData (Pr (RadSp k r z z' π π')) r) (hAL : IsActualLevel X L)
    (μ : Measure (Mt k r)) [SFinite μ] (hμ : B.IsHaarOn (Glev k r (Fin.last r)) μ) (l : Fin r) (le : Letter ℂ S)
    (hY : conj le.pt = le.pt) (K : Submodule ℂ (RadSp k r z z' π π'))
    (hKop : ∀ (j : Fin 6) Φ, Φ ∈ K → X.op l j Φ ∈ K) (hKlc : K ≤ lcSub k r z z' π π')
    (c : Fin r → ℂ) (t : ℂ) (ht : t ≠ 0)
    (hL2 : ∀ x y : Ix S → RadSp k r z z' π π', (∀ b, x b ∈ K) → (∀ b, y b ∈ K) →
      ∀ b, LevelSquareIntegrable μ l.succ (x b) (Function.update c l t) ∧ LevelSquareIntegrable μ l.succ (y b) (Function.update c l t))
    (hDf : ∀ x y : Ix S → RadSp k r z z' π π', (∀ b, x b ∈ K) → (∀ b, y b ∈ K) →
      DifferentiableAt ℝ (Dens μ l x y c) t)
    (hLb : ∀ x y : Ix S → RadSp k r z z' π π', (∀ b, x b ∈ K) → (∀ b, y b ∈ K) →
      wirt true (fun t => form μ l.succ x y (Function.update c l t)) t =
        form μ l.succ (fun b => X.op l 2 (X.op l 0 (x b))) y (Function.update c l t) +
          form μ l.succ x (fun b => X.op l 5 (X.op l 3 (y b))) (Function.update c l t) ∧
      wirt false (fun t => form μ l.succ x y (Function.update c l t)) t =
        form μ l.succ (fun b => X.op l 5 (X.op l 3 (x b))) y (Function.update c l t) +
          form μ l.succ x (fun b => X.op l 2 (X.op l 0 (y b))) (Function.update c l t))
    (u v : Ix S → RadSp k r z z' π π') (hu : ∀ b, u b ∈ K) (hv : ∀ b, v b ∈ K) :
    Dens μ l (act (ivlet (site L l) le) u) (act (vlet (site L l) le) v) c t =
      Dens μ l u v c t + (if le.plus then (-1 : ℂ) else 1) *
        wirt (!le.plus) (Dens μ l u (act (eU le.intersection_update_fsHerm_neg_one 1 0 : SlopeTestRemainingChoices S (Pr (RadSp k r z z' π π'))) v) c) t := by sorry
