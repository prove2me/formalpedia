-- Prove2me | Theorems.hex_2b.hex_f6.Thm_Formalism_L2_PairingIndexBounds_Ent_map_hvO
-- name    : Formalism.L2.PairingIndexBounds.Ent.map_hvO
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T16:08:14.614629+00:00
-- url     : https://prove2.me/theorems/2bf605e6-ca40-5dcc-9f3a-3ad1b6bb9959
-- title:
--   Ent: map hv O
-- statement:
--   The Ent construction uses the map hv O property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/YVMapRowAct.lean#L25-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/YVMapRowAct.lean#L25-L30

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

theorem Formalism.L2.PairingIndexBounds.Ent.map_hvO (f : A →+* A') {n : ℕ} (x : Fin n → ℕ → A) (y : Matrix (Fin n) (Fin n) A) (c : ℕ) (h : Fin c → ℕ) :
    f (hvO x y c h) = hvO (fun a i => f (x a i)) (y.map f) c h := by sorry
