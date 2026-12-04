-- Prove2me | Theorems.hex_36.hex_c8.Thm_Formalism_L2_PairingIndexBounds_Xf_wCocycle_of
-- name    : Formalism.L2.PairingIndexBounds.Xf.wCocycle_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T05:44:51.739428+00:00
-- url     : https://prove2.me/theorems/36c843d9-f6ab-54dd-a2e0-e5c3554b9c41
-- title:
--   Xf: w Cocycle of
-- statement:
--   The Xf construction uses the w Cocycle of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/LatticeNormPowers/NegOneZpowEqOfParity.lean#L141-L216
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/LatticeNormPowers/NegOneZpowEqOfParity.lean#L141-L216

import Definitions.hex_63.hex_55.Def_Formalism_LocalToGlobal_PairingIndexBounds_HalvesRecursion_RecursiveLatticeMembership_MemLamOfIff
import Definitions.hex_8a.hex_3c.Def_Formalism_LocalToGlobal_PairingIndexBounds_LatticeNormPowers_NegOneZpowEqOfParity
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
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Xf
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta
variable {D : D7} {N N' : ℕ}

theorem Formalism.L2.PairingIndexBounds.Xf.wCocycle_of (hA : Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.HfIntRec) (D : D7) : wCocycle D := by sorry
