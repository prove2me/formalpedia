-- Prove2me | Theorems.hex_02.hex_21.Thm_Formalism_FourierDecayAlt_P_CutSE_Comp0_dw_add_loc
-- name    : Formalism.FourierDecayAlt.P.CutSE.Comp0.dw_add_loc
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T16:12:12.083879+00:00
-- url     : https://prove2.me/theorems/0221c22b-9076-519c-8e17-6aa106e889d4
-- title:
--   Comp0: dw add loc
-- statement:
--   The Comp0 construction uses the dw add loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SpectralCompositionZero.lean#L29-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SpectralCompositionZero.lean#L29-L42

import Definitions.hex_b3.hex_8e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDSOpR
import Definitions.hex_3c.hex_8e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFOpOKMulGPf
import Definitions.hex_ff.hex_b6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellVanishingOfCommute
import Definitions.hex_d3.hex_99.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SpectralCompositionZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped Matrix ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism.FourierDecayAlt.P.CutSE.Comp0
variable {k r : ℕ} {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup E']
  [NormedSpace ℂ E']

theorem Formalism.FourierDecayAlt.P.CutSE.Comp0.dw_add_loc {O UU : Set (B.Mat k r)} (hO : IsOpen O) (hOU : ∀ g ∈ B.GV k r, g ∈ O → g ∈ UU)
    {w : List (Bool × B.Mat k r)} (hw : ∀ x ∈ w, B.inLie k r x.2) {f₁ f₂ : B.Mat k r → E}
    (h₁ : B.CkOn ⊤ UU f₁) (h₂ : B.CkOn ⊤ UU f₂) :
    ∀ g ∈ B.GV k r, g ∈ O → BetaSesquilinearity.Dw w (fun g => f₁ g + f₂ g) g = BetaSesquilinearity.Dw w f₁ g + BetaSesquilinearity.Dw w f₂ g := by sorry
