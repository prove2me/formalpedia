-- Prove2me | Theorems.hex_1d.hex_bd.Thm_Formalism_FourierDecayAlt_P_CutSH_span_step
-- name    : Formalism.FourierDecayAlt.P.CutSH.span_step
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:12:35.047344+00:00
-- url     : https://prove2.me/theorems/1dbd5ab3-4f1a-58d5-84e6-b0dd7cd50477
-- title:
--   Cut SH: span step
-- statement:
--   The Cut SH construction uses the span step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSHAsm.lean#L184-L196
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSHAsm.lean#L184-L196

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
variable {P : M.Par} {T : D.LevTower P.k P.r Wp Wq} {j : ℕ} {hj : j + 1 ≤ P.r}

theorem Formalism.FourierDecayAlt.P.CutSH.span_step
    (Tt : RadSp P.k (P.r - j) (T.bs j).z (T.bs j).z' (T.bs j).π (T.bs j).π' →ₗ[ℂ]
      RadSp P.k (P.r - (j + 1)) (T.bs (j + 1)).z (T.bs (j + 1)).z' (T.bs (j + 1)).π (T.bs (j + 1)).π')
    (A : Module.End ℂ (RadSp P.k (P.r - j) (T.bs j).z (T.bs j).z' (T.bs j).π (T.bs j).π'))
    (K : Submodule ℂ (RadSp P.k (P.r - (j + 1)) (T.bs (j + 1)).z (T.bs (j + 1)).z' (T.bs (j + 1)).π (T.bs (j + 1)).π'))
    (s : Set (RadSp P.k (P.r - j) (T.bs j).z (T.bs j).z' (T.bs j).π (T.bs j).π')) (hgen : ∀ Ψ ∈ s, Tt (A Ψ) ∈ K) :
    ∀ Ψ ∈ Submodule.span ℂ s, Tt (A Ψ) ∈ K := by sorry
