-- Prove2me | Theorems.hex_12.hex_ad.Thm_UpperTheory_orbitalFiber_stabilizer_finite
-- name    : UpperTheory.orbitalFiber_stabilizer_finite
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T18:22:00.49975+00:00
-- url     : https://prove2.me/theorems/12ad3d13-7b9c-5400-8438-a543d0d01682
-- title:
--   Upper Theory: orbital Fiber stabilizer finite
-- statement:
--   The Upper Theory construction uses the orbital Fiber stabilizer finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/OrbitalFiberStabilizerFinite.lean#L5-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/OrbitalFiberStabilizerFinite.lean#L5-L37

import Definitions.hex_f9.hex_b8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_FibAbs
import Definitions.hex_d0.hex_4f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_OrbitalFiberStabilizerFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory

theorem UpperTheory.orbitalFiber_stabilizer_finite : UpperTheory.V.Z.Sym.Glob.Fib.StabFin := by sorry
