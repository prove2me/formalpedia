-- Prove2me | Theorems.hex_1d.hex_52.Thm_Formalism_FourierDecayAlt_P_CutMP_JfS_Sym_mat_eq_mulVec_bvec
-- name    : Formalism.FourierDecayAlt.P.CutMP.JfS.Sym.mat_eq_mulVec_bvec
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T00:29:47.214478+00:00
-- url     : https://prove2.me/theorems/1d524e86-3861-59d8-b003-ba8a3b72c99e
-- title:
--   Sym: mat eq mul Vec bvec
-- statement:
--   The Sym construction uses the mat eq mul Vec bvec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJfSSymExp.lean#L103-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJfSSymExp.lean#L103-L104

import Definitions.hex_9a.hex_72.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJfSSymDefs
import Definitions.hex_e0.hex_e9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJfSSymExp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JfS Formalism.FourierDecayAlt.P.CutMP.JfS.Sym
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}

theorem Formalism.FourierDecayAlt.P.CutMP.JfS.Sym.mat_eq_mulVec_bvec {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) : M i j = (M *ᵥ bvec j) i := by sorry
