-- Prove2me | Theorems.hex_32.hex_c9.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_UC_mul_wP_apply
-- name    : Formalism.FourierDecayAlt.P.StabilizerDisintegration.UC.mul_wP_apply
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:17:03.536706+00:00
-- url     : https://prove2.me/theorems/32c98cfd-0498-5226-9921-306cd8530dd1
-- title:
--   UC: mul w P apply
-- statement:
--   The UC construction uses the mul w P apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SubMulRight.lean#L306-L307
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SubMulRight.lean#L306-L307

import Definitions.hex_b3.hex_f1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsHaarStabilizer
import Definitions.hex_6c.hex_a3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InverseSplitting
import Definitions.hex_e2.hex_7f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SubMulRight
import Theorems.hex_51.hex_1a.Thm_Formalism_FourierDecayAlt_P_Ux2_mul_wP_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.StabilizerDisintegration Formalism.FourierDecayAlt.P.StabilizerDisintegration.UC
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ComplexConjugate
noncomputable section
variable {m : ℕ} (σ : Equiv.Perm (Fin m))

theorem Formalism.FourierDecayAlt.P.StabilizerDisintegration.UC.mul_wP_apply (M : Matrix (Fin m) (Fin m) ℂ) (i j : Fin m) : (M * U.wP σ) i j = M i (σ.symm j) := by sorry
