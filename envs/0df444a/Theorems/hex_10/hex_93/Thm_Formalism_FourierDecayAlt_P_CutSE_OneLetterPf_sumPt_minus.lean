-- Prove2me | Theorems.hex_10.hex_93.Thm_Formalism_FourierDecayAlt_P_CutSE_OneLetterPf_sumPt_minus
-- name    : Formalism.FourierDecayAlt.P.CutSE.OneLetterPf.sumPt_minus
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T06:19:34.764372+00:00
-- url     : https://prove2.me/theorems/10934015-2b88-5a71-828b-de412da4c7e6
-- title:
--   One Letter Pf: sum Pt minus
-- statement:
--   The One Letter Pf construction uses the sum Pt minus property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSEOneLetterDens.lean#L365-L385
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSEOneLetterDens.lean#L365-L385

import Definitions.hex_09.hex_48.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSE2
import Definitions.hex_67.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositionInsertionDiagonalCompat
import Definitions.hex_23.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSEOneLetterDens
import Theorems.hex_fe.hex_f3.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_pt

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

theorem Formalism.FourierDecayAlt.P.CutSE.OneLetterPf.sumPt_minus (X : ActualOps k r z z' π π') (L : R.LevelData (Pr (RadSp k r z z' π π')) r)
    (hAL : IsActualLevel X L) (l : Fin r) (le : Letter ℂ S) (hp : le.plus = false) (hY : conj le.pt = le.pt)
    (u v : Ix S → RadSp k r z z' π π') (p : Fin r → ℂ) (ht : p l ≠ 0) (h : Mx k r) :
    ∑ y, B.hsInner (vl (act (ivlet (site L l) le) u y) p h) (vl (act (vlet (site L l) le) v y) p h) =
      ∑ y, B.hsInner (vl (u y) p h) (vl (v y) p h) +
      (-(p l)⁻¹) * ∑ y, B.hsInner (vl (u y) p h) (vl (act (eU le.intersection_update_fsHerm_neg_one 1 0) v y) p h) -
      (-∑ y, B.hsInner (vl (X.op l 2 (X.op l 0 (u y))) p h) (vl (act (eU le.intersection_update_fsHerm_neg_one 1 0) v y) p h)) -
      (-∑ y, B.hsInner (vl (u y) p h) (vl (X.op l 5 (X.op l 3 (act (eU le.intersection_update_fsHerm_neg_one 1 0) v y))) p h)) := by sorry
