-- Prove2me | Theorems.hex_44.hex_8a.Thm_Formalism_FourierDecayAlt_P_TBBx3_posAt_of_thmP
-- name    : Formalism.FourierDecayAlt.P.TBBx3.posAt_of_thmP
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T17:49:41.519303+00:00
-- url     : https://prove2.me/theorems/448a5995-7354-55e2-95ae-6d0d488c3cc2
-- title:
--   TBBx3: pos At of thm P
-- statement:
--   The TBBx3 construction uses the pos At of thm P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HeadContinuityAtZeroOfStandard.lean#L104-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HeadContinuityAtZeroOfStandard.lean#L104-L136

import Definitions.hex_06.hex_97.Def_Formalism_HermitianCurvature_StatementTBB
import Definitions.hex_4f.hex_94.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TheoremPIntegralOfPlaces
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
import Definitions.hex_9c.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSettingBis
import Definitions.hex_66.hex_05.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelFormSesquilinearFiniteClass
import Definitions.hex_1b.hex_7a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositiveDensityModerateGrowth
import Definitions.hex_60.hex_0b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SlicesFiniteRegularityBuilt
import Definitions.hex_dd.hex_61.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HeadContinuityAtZeroOfStandard
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.TBBx3
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Filter Topology MeasureTheory
open scoped ComplexConjugate ENNReal
noncomputable section
variable {P : M.Par} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]

theorem Formalism.FourierDecayAlt.P.TBBx3.posAt_of_thmP (hTP : P5.ThmPActual) (p : KB.Pl P Wp Wq) (nn : ℝ → ℝ) (F : B.Mat P.k P.r → (Wq →L[ℂ] Wp))
    (Y : Finset ℝ) (N : ℕ) (A : ℝ) (mm : ℕ) (hnn : ∀ y, 0 ≤ nn y) (hA : P5.Auser P N + 1 ≤ A)
    (hmm : P5.mmUser P N ≤ mm)
    (hdata : ∀ j : Fin (P.r + 1),
      ∃ (X : Q.ActualOps (JC.parLev P j).k (JC.parLev P j).r (p.T.bs j).z (p.T.bs j).z' (p.T.bs j).π (p.T.bs j).π')
        (μ : Measure (Formalism.QuantumDeterminants.Mt (JC.parLev P j).k (JC.parLev P j).r))
        (L : R.LevelData (Q.Pr (Q.RadSp (JC.parLev P j).k (JC.parLev P j).r (p.T.bs j).z (p.T.bs j).z' (p.T.bs j).π
          (p.T.bs j).π')) (JC.parLev P j).r)
        (st : Fr.Start (Q.Pr (Q.RadSp (JC.parLev P j).k (JC.parLev P j).r (p.T.bs j).z (p.T.bs j).z' (p.T.bs j).π
          (p.T.bs j).π'))),
        P5.IsData (JC.parLev P j) (p.T.bs j).z (p.T.bs j).z' (p.T.bs j).π (p.T.bs j).π' X μ L st p.l0 ∧
        ∀ w, (TBB.AdmW P p.l0 Y w ∧ w.length ≤ N) →
          P5.WordOK (JC.parLev P j) (p.T.bs j).z (p.T.bs j).z' (p.T.bs j).π (p.T.bs j).π' st p.l0 (D.positionted w))
    (hslice : ∀ (j : ℕ) (hj : j ≤ P.r) (w : List C.Letter), TBB.AdmW P p.l0 Y w → w.length ≤ N →
      ∀ (h : C.LPt) (hh : D.IsLocPt h j) (a : Wd.Ix (Fin w.length)),
        ∃ ε : ℝ, 0 < ε ∧ JC.CCCoefM (p.T.bs j) A mm ε (KB.slv p.T F j hj w h hh.2 a)) :
    TBB.PosAt p nn F Y N := by sorry
