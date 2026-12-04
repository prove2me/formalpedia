-- Prove2me | Theorems.hex_2e.hex_17.Thm_Formalism_FourierDecayAlt_P_CutSH_class0_form
-- name    : Formalism.FourierDecayAlt.P.CutSH.class0_form
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T21:51:26.733327+00:00
-- url     : https://prove2.me/theorems/2e17a868-8eae-56c4-9069-fea2cc1f6856
-- title:
--   Cut SH: class0 form
-- statement:
--   The Cut SH construction uses the class0 form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSHAsm.lean#L51-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSHAsm.lean#L51-L91

import Definitions.hex_66.hex_87.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSH2
import Definitions.hex_6b.hex_e1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelPointCoordinates
import Definitions.hex_dd.hex_ca.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSHAsm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped ComplexConjugate ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSH
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P.PBH
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]

theorem Formalism.FourierDecayAlt.P.CutSH.class0_form (hU : UUiwScalar) (S : Type) [Fintype S] [DecidableEq S] (P : M.Par)
    (T : D.LevTower P.k P.r Wp Wq) (j : ℕ) (hj : j + 1 ≤ P.r)
    (Lj : R.LevelData (Pr (RadSp P.k (P.r - j) (T.bs j).z (T.bs j).z' (T.bs j).π (T.bs j).π')) (P.r - j))
    (stj : Fr.Start (Pr (RadSp P.k (P.r - j) (T.bs j).z (T.bs j).z' (T.bs j).π (T.bs j).π'))) (l0 : ℕ) :
    ∀ (i : Fin ((JC.parLev P j).r + 1))
      (Ψ : RadSp (JC.parLev P j).k (JC.parLev P j).r (T.bs j).z (T.bs j).z' (T.bs j).π (T.bs j).π'),
      HerGenC S (JC.parLev P j) (T.bs j).z (T.bs j).z' (T.bs j).π (T.bs j).π' Lj stj l0 (T.bs j) i Ψ → i = 0 →
      ∃ (F : B.Mat P.k (P.r - j) → (Wq →L[ℂ] Wp))
        (Φ : RadSp (JC.parLev P j).k (JC.parLev P j).r (T.bs j).z (T.bs j).z' (T.bs j).π (T.bs j).π') (s κ : ℂ),
        JFOKCpt (JC.parLev P j) (T.bs j).z (T.bs j).z' F ∧
        IsRadJF (JC.parLev P j) (T.bs j).z (T.bs j).z' (T.bs j).π (T.bs j).π' (T.bs j) F Φ ∧
        ∀ c g, (Ψ : Fn (JC.parLev P j).k (JC.parLev P j).r (Wq →L[ℂ] Wp)) c g =
          (κ * fsv s (c ⟨0, by change 0 < P.r - j; omega⟩)) •
            (Φ : Fn (JC.parLev P j).k (JC.parLev P j).r (Wq →L[ℂ] Wp)) c g := by sorry
