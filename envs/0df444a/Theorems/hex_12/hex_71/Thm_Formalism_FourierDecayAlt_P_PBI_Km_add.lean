-- Prove2me | Theorems.hex_12.hex_71.Thm_Formalism_FourierDecayAlt_P_PBI_Km_add
-- name    : Formalism.FourierDecayAlt.P.PBI.Km_add
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T19:20:30.719274+00:00
-- url     : https://prove2.me/theorems/127183d6-5e97-4edd-99f1-790aff2aad0e
-- title:
--   PBI: Km add
-- statement:
--   The PBI construction uses the Km add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SqrtDivMulEqSqrtMul.lean#L116-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SqrtDivMulEqSqrtMul.lean#L116-L128

import Definitions.hex_9b.hex_43.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HcoSmulRight
import Definitions.hex_fb.hex_ce.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SqrtDivMulEqSqrtMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBI
open Finset Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ComplexConjugate
noncomputable section
variable {r : ℕ} (T T' : ℝ) (Zm : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ)

theorem Formalism.FourierDecayAlt.P.PBI.Km_add : Km T T' Zm + (Km T T' Zm)ᴴ = Rm T T' Zm - Qm Zm * Rm T T' Zm * Qm Zm := by sorry
