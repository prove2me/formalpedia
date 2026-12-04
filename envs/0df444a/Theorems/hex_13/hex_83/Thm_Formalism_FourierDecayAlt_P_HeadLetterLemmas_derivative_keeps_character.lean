-- Prove2me | Theorems.hex_13.hex_83.Thm_Formalism_FourierDecayAlt_P_HeadLetterLemmas_derivative_keeps_character
-- name    : Formalism.FourierDecayAlt.P.HeadLetterLemmas.derivative_keeps_character
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T00:51:25.309922+00:00
-- url     : https://prove2.me/theorems/13834115-ec77-5f48-a9bf-b6f534846029
-- title:
--   Head Letter Lemmas: derivative keeps character
-- statement:
--   The Head Letter Lemmas construction uses the derivative keeps character property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/DerivativeKeepsCharacter.lean#L17-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/DerivativeKeepsCharacter.lean#L17-L39

import Definitions.hex_8a.hex_1a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleOfEq
import Definitions.hex_60.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HpkMulSingleEsI
import Definitions.hex_e0.hex_c2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WeylCellMulVecBasis
import Definitions.hex_f1.hex_d2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WeylCellConjTransposeMulApply
import Definitions.hex_22.hex_06.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DerivativeKeepsCharacter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.HeadLetterLemmas
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.P.Qx5

theorem Formalism.FourierDecayAlt.P.HeadLetterLemmas.derivative_keeps_character {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {k r j : ℕ} (hj : j + 1 ≤ r)
    (z : Fin (2 * r + k + 1) → ℂ) {Dm : Set (Q.Mx k r)} (hD : IsOpen Dm)
    (hDm : ∀ g ∈ Q.Glev k r 0 ∩ Dm, ∀ a : Fin j → ℂ, LevelPointCoordinates.nL k r j hj a * g ∈ Dm)
    (p q : Fin (2 * r + k + 1)) (w : VS k r 0 Dm E)
    (hw : ∀ g ∈ Q.Glev k r 0 ∩ Dm, ∀ a : Fin j → ℂ,
      (w : Q.Mx k r → E) (LevelPointCoordinates.nL k r j hj a * g) = psi k r z cStd (LevelPointCoordinates.nL k r j hj a) • (w : Q.Mx k r → E) g)
    (g : Q.Mx k r) (hg : g ∈ Q.Glev k r 0 ∩ Dm) (a : Fin j → ℂ) :
    ((PBG.E0 hD p q w : VS k r 0 Dm E) : Q.Mx k r → E) (LevelPointCoordinates.nL k r j hj a * g) =
      psi k r z cStd (LevelPointCoordinates.nL k r j hj a) • ((PBG.E0 hD p q w : VS k r 0 Dm E) : Q.Mx k r → E) g := by sorry
