-- Prove2me | Theorems.hex_0a.hex_0f.Thm_Formalism_L2_PairingIndexBounds_Ent_hvO_mul
-- name    : Formalism.L2.PairingIndexBounds.Ent.hvO_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T16:01:37.852412+00:00
-- url     : https://prove2.me/theorems/0a0fc442-e108-56a0-8987-2427d33bdad8
-- title:
--   Ent: hv O mul
-- statement:
--   The Ent construction uses the hv O mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/YVMapRowAct.lean#L42-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/YVMapRowAct.lean#L42-L48

import Definitions.hex_19.hex_46.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_FinalTheorems
import Definitions.hex_c1.hex_5a.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_YVMapRowAct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Ent
open Formalism.GradedWeylDivisibility Formalism.L2.G.Model.TS Formalism.L2.G.Pend
variable {A A' : Type*} [CommRing A] [CommRing A']

theorem Formalism.L2.PairingIndexBounds.Ent.hvO_mul {n : ℕ} (g : Matrix (Fin n) (Fin n) A) (x : Fin n → ℕ → A) (y : Matrix (Fin n) (Fin n) A) (c : ℕ) (h : Fin c → ℕ) :
    hvO (mulC g x) (g * y) c h = g.det ^ c * hvO x y c h := by sorry
