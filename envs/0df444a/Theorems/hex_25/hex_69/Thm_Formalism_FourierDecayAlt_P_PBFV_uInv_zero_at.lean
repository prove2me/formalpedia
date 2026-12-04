-- Prove2me | Theorems.hex_25.hex_69.Thm_Formalism_FourierDecayAlt_P_PBFV_uInv_zero_at
-- name    : Formalism.FourierDecayAlt.P.PBFV.uInv_zero_at
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T21:53:16.103745+00:00
-- url     : https://prove2.me/theorems/2569419a-fa18-5284-9fe5-1d5624bb5778
-- title:
--   PBFV: u Inv zero at
-- statement:
--   The PBFV construction uses the u Inv zero at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/UInvZeroAt.lean#L16-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/UInvZeroAt.lean#L16-L26

import Definitions.hex_c0.hex_93.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_VectorIsomorphismLevels
import Definitions.hex_37.hex_9e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBFCstmt
import Definitions.hex_b7.hex_95.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LiftClosedUnderOperations
import Definitions.hex_f0.hex_87.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UInvZeroAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBFV
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]

theorem Formalism.FourierDecayAlt.P.PBFV.uInv_zero_at (s : ℂ) (g : B.Mat k r) :
    ∀ (w : List C.Letter) (x : Wd.Ix (Fin w.length) → B.Mat k r → (Wq →L[ℂ] Wp)),
      (∀ e', x e' g = 0) → ∀ e, KB.uInv s w x e g = 0
  := by sorry
