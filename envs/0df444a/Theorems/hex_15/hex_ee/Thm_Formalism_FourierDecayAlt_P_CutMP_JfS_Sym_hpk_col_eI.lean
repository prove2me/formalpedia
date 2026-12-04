-- Prove2me | Theorems.hex_15.hex_ee.Thm_Formalism_FourierDecayAlt_P_CutMP_JfS_Sym_hpk_col_eI
-- name    : Formalism.FourierDecayAlt.P.CutMP.JfS.Sym.hpk_col_eI
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T00:32:53.961878+00:00
-- url     : https://prove2.me/theorems/15eeaf48-a47e-5112-acfb-51d240c12755
-- title:
--   Sym: hpk col e I
-- statement:
--   The Sym construction uses the hpk col e I property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJfSSymExp.lean#L114-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJfSSymExp.lean#L114-L120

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

theorem Formalism.FourierDecayAlt.P.CutMP.JfS.Sym.hpk_col_eI (c : Fin r) (i : Fin (2 * r + k + 1)) :
    Hpk k r i (eI k r c) = if i = esI k r c then 1 else 0 := by sorry
