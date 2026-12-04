-- Prove2me | Theorems.hex_14.hex_4d.Thm_Formalism_FourierDecayAlt_P_CutMP_CapInv_right_AAvop
-- name    : Formalism.FourierDecayAlt.P.CutMP.CapInv.right_AAvop
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T21:48:23.004534+00:00
-- url     : https://prove2.me/theorems/144dcc94-b23d-5b30-81ff-b5a780a2b69d
-- title:
--   Cap Inv: right AAvop
-- statement:
--   The Cap Inv construction uses the right AAvop property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDCapAInv.lean#L191-L272
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDCapAInv.lean#L191-L272

import Definitions.hex_2b.hex_9e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapAGrp
import Definitions.hex_0c.hex_44.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CapAdInv
import Definitions.hex_56.hex_44.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegrableCsmul
import Definitions.hex_25.hex_0b.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_AAInvTrans
import Definitions.hex_40.hex_b9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapAInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.CapInv
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.P.BetaSesquilinearity Formalism.FourierDecayAlt.P.JFxB Formalism.FourierDecayAlt.P.JFxE
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem Formalism.FourierDecayAlt.P.CutMP.CapInv.right_AAvop {z' : Fin (2 * r + k + 1) → ℂ} (f : Mat k r → E) (hf : CkOn ((r : ℕ) : ℕ∞) (GV k r) f)
    {s' : Mat k r} (hs' : s' ∈ Sset k r z') (ell : ℂ) {g : Mat k r} (hg : g ∈ GV k r) :
    C3.AAvop k r r le_rfl ell (fun x => f (x * s')) g = C3.AAvop k r r le_rfl ell f (g * s') := by sorry
