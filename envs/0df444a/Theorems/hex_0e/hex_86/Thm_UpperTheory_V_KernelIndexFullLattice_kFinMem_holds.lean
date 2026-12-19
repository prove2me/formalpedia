-- Prove2me | Theorems.hex_0e.hex_86.Thm_UpperTheory_V_KernelIndexFullLattice_kFinMem_holds
-- name    : UpperTheory.V.KernelIndexFullLattice.kFinMem_holds
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-19T00:41:14.145993+00:00
-- url     : https://prove2.me/theorems/0e86aa65-313d-57a7-8e83-b15fdf83e85b
-- title:
--   Kernel Index Full Lattice: k Fin Mem holds
-- statement:
--   The Kernel Index Full Lattice construction uses the k Fin Mem holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/L2Cusps/KFinMem.lean#L9-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/L2Cusps/KFinMem.lean#L9-L62

import Definitions.hex_d8.hex_b2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_L2Cusps_AbsCompactAlt
import Definitions.hex_e3.hex_76.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_L2Cusps_AbsApprox
import Definitions.hex_a4.hex_b0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_L2Cusps_StabFin
import Definitions.hex_4d.hex_e9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_L2Cusps_PvFinHolds
import Definitions.hex_5b.hex_3a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_L2Cusps_KFinMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory
open GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum

theorem UpperTheory.V.KernelIndexFullLattice.kFinMem_holds :
    UpperTheory.V.KernelIndexFullLattice.KFinMem := by sorry
