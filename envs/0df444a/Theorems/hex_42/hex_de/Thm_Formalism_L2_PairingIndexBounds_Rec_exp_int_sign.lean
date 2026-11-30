-- Prove2me | Theorems.hex_42.hex_de.Thm_Formalism_L2_PairingIndexBounds_Rec_exp_int_sign
-- name    : Formalism.L2.PairingIndexBounds.Rec.exp_int_sign
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T18:29:11.3249+00:00
-- url     : https://prove2.me/theorems/42deff59-bcff-5a46-891d-77734d9d1321
-- title:
--   Rec: exp int sign
-- statement:
--   The Rec construction uses the exp int sign property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/HalvesRecursion/RecursiveLatticeMembership/Bridge.lean#L18-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/HalvesRecursion/RecursiveLatticeMembership/Bridge.lean#L18-L21

import Definitions.hex_8e.hex_62.Def_Formalism_LocalToGlobal_PairingIndexBounds_HalvesRecursion_Statement
import Definitions.hex_e1.hex_fe.Def_Formalism_LocalToGlobal_PairingIndexBounds_HalvesRecursion_RecursiveLatticeMembership_Bridge
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Rec
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta Formalism.L2.PairingIndexBounds.Mv Formalism.L2.Th1.H Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity

theorem Formalism.L2.PairingIndexBounds.Rec.exp_int_sign (b : ℤ) :
    Complex.exp (-((Real.pi : ℂ) * Complex.I * (b : ℂ))) = Complex.exp ((Real.pi : ℂ) * Complex.I * (b : ℂ)) := by sorry
