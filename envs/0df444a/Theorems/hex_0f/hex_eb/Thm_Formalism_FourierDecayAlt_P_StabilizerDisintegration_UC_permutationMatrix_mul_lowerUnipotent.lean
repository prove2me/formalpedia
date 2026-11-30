-- Prove2me | Theorems.hex_0f.hex_eb.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_UC_permutationMatrix_mul_lowerUnipotent
-- name    : Formalism.FourierDecayAlt.P.StabilizerDisintegration.UC.permutationMatrix_mul_lowerUnipotent
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:15:18.953261+00:00
-- url     : https://prove2.me/theorems/0febb6e8-d147-54e9-b927-23b8f85c46eb
-- title:
--   UC: permutation Matrix mul lower Unipotent
-- statement:
--   The UC construction uses the permutation Matrix mul lower Unipotent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SubMulRight.lean#L336-L349
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SubMulRight.lean#L336-L349

import Definitions.hex_b3.hex_f1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsHaarStabilizer
import Definitions.hex_6c.hex_a3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InverseSplitting
import Definitions.hex_e2.hex_7f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SubMulRight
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

theorem Formalism.FourierDecayAlt.P.StabilizerDisintegration.UC.permutationMatrix_mul_lowerUnipotent (y : C2.LPidx σ.symm → ℂ) :
    U.wP σ * U.lowW σ (fun l => y ((iota σ).symm l)) = lowP σ.symm y * U.wP σ := by sorry
