-- Prove2me | Theorems.hex_38.hex_ff.Thm_Formalism_IndefR_Fin_SelfDualLatticeFinitePlaces_self_dual_lattice_is_self_dual
-- name    : Formalism.IndefR.Fin.SelfDualLatticeFinitePlaces.self_dual_lattice_is_self_dual
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T09:44:52.588156+00:00
-- url     : https://prove2.me/theorems/38ffe23a-159e-5200-83ab-ecfdca184d5c
-- title:
--   Self Dual Lattice Finite Places: self dual lattice is self dual
-- statement:
--   The Self Dual Lattice Finite Places construction uses the self dual lattice is self dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/SelfDualLatticeIsSelfDual.lean#L33-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/SelfDualLatticeIsSelfDual.lean#L33-L66

import Definitions.hex_49.hex_cb.Def_Formalism_LocalToGlobal_IndefiniteReal_LocalNewformFunction
import Definitions.hex_24.hex_37.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_SelfDualLatticeIsSelfDual
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta IsDedekindDomain NumberField
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.SelfDualLatticeFinitePlaces
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem Formalism.IndefR.Fin.SelfDualLatticeFinitePlaces.self_dual_lattice_is_self_dual (V : HSp D) : Datum.IsSelfDualC V (l0s V) := by sorry
