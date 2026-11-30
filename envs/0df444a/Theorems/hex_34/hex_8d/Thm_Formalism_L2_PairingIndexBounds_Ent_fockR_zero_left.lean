-- Prove2me | Theorems.hex_34.hex_8d.Thm_Formalism_L2_PairingIndexBounds_Ent_fockR_zero_left
-- name    : Formalism.L2.PairingIndexBounds.Ent.fockR_zero_left
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T15:35:05.856076+00:00
-- url     : https://prove2.me/theorems/348daae0-d06f-52c0-aa61-b8f23da2d29f
-- title:
--   Ent: fock R zero left
-- statement:
--   The Ent construction uses the fock R zero left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/FockRSmulLeft.lean#L33-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/FockRSmulLeft.lean#L33-L35

import Definitions.hex_f4.hex_ad.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_InterpolationHolds
import Definitions.hex_1f.hex_05.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_FockRSmulLeft
import Theorems.hex_f3.hex_6e.Thm_Formalism_L2_G_Model_TS_fockR_zero_left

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
open Formalism.GradedWeylDivisibility Formalism.L2.G.Model.TS Formalism.MainNotions.G

theorem Formalism.L2.PairingIndexBounds.Ent.fockR_zero_left {σ R : Type} [CommRing R] (g : MvPolynomial σ R) : fockR 0 g = 0 := by sorry
