-- Prove2me | Theorems.hex_06.hex_e2.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_A_mat_ext_mulVec
-- name    : Formalism.FourierDecayAlt.P.StabilizerDisintegration.A.mat_ext_mulVec
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T11:39:29.055533+00:00
-- url     : https://prove2.me/theorems/06e21544-b37c-5632-bdde-97fd4e9d5f30
-- title:
--   A: mat ext mul Vec
-- statement:
--   The A construction uses the mat ext mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/MatExtMulVec.lean#L43-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/MatExtMulVec.lean#L43-L46

import Definitions.hex_b3.hex_f1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsHaarStabilizer
import Definitions.hex_9b.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ZhatSectionExists
import Definitions.hex_ae.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MatExtMulVec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.StabilizerDisintegration Formalism.FourierDecayAlt.P.StabilizerDisintegration.A
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.Dx2.DF
open scoped ComplexConjugate
noncomputable section
variable {k r : ℕ}

theorem Formalism.FourierDecayAlt.P.StabilizerDisintegration.A.mat_ext_mulVec {n : ℕ} {M N : Matrix (Fin n) (Fin n) ℂ} (h : ∀ x, M *ᵥ x = N *ᵥ x) : M = N := by sorry
