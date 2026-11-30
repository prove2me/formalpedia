-- Prove2me | Theorems.hex_0e.hex_5f.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_UC_lowerUnipotent_symm_apply
-- name    : Formalism.FourierDecayAlt.P.StabilizerDisintegration.UC.lowerUnipotent_symm_apply
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:16:37.42107+00:00
-- url     : https://prove2.me/theorems/0e5f6978-9a98-5ac8-9490-7c31ae5eec91
-- title:
--   UC: lower Unipotent symm apply
-- statement:
--   The UC construction uses the lower Unipotent symm apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SubMulRight.lean#L314-L334
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SubMulRight.lean#L314-L334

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

theorem Formalism.FourierDecayAlt.P.StabilizerDisintegration.UC.lowerUnipotent_symm_apply (y : C2.LPidx σ.symm → ℂ) (i j : Fin m) :
    lowP σ.symm y i j = (1 : Matrix (Fin m) (Fin m) ℂ) i j +
      if h : j < i ∧ σ.symm.symm j < σ.symm.symm i then y ⟨(i, j), h⟩ else 0 := by sorry
